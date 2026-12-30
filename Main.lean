/-
Adapted from https://github.com/leanprover/lean4checker/blob/master/Main.lean
and
https://github.com/kim-em/lean-training-data/blob/master/scripts/declaration_types.lean
-/

import Lean
import Lean.CoreM
import Lean.Replay
import Lean.Environment
import Lean.Util.CollectAxioms
open Lean Meta Core

def Lean.ConstantInfo.kind : ConstantInfo → String
  | .axiomInfo  _ => "axiom"
  | .defnInfo   _ => "def"
  | .thmInfo    _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo   _ => "quot" -- Not sure what this is!
  | .inductInfo _ => "inductive"
  | .ctorInfo   _ => "constructor"
  | .recInfo    _ => "recursor"

def AllowedAxioms := [`propext, `Quot.sound, `Classical.choice]


partial def collect (c : Name) (skipNames: List String) : CollectAxioms.M Unit := do
  let collectExpr (e : Expr) : CollectAxioms.M Unit := e.getUsedConstants.forM fun c => collect c skipNames
  let s ← get
  unless s.visited.contains c || c.toString ∈ skipNames do
    modify fun s => { s with visited := s.visited.insert c }
    let env ← read
    -- We should take the constant from the kernel env, which may differ from the one in the elab
    -- env in case of (async) errors.
    match env.checked.get.find? c with
    | some (ConstantInfo.axiomInfo v)  =>
        modify fun s => { s with axioms := (s.axioms.push c) }
        collectExpr v.type
    | some (ConstantInfo.defnInfo v)   => collectExpr v.type *> collectExpr v.value
    | some (ConstantInfo.thmInfo v)    => collectExpr v.type *> collectExpr v.value
    | some (ConstantInfo.opaqueInfo v) => collectExpr v.type *> collectExpr v.value
    | some (ConstantInfo.quotInfo _)   => pure ()
    | some (ConstantInfo.ctorInfo v)   => collectExpr v.type
    | some (ConstantInfo.recInfo v)    => collectExpr v.type
    | some (ConstantInfo.inductInfo v) => collectExpr v.type *> v.ctors.forM fun ctor => collect ctor skipNames
    | none                             => pure ()


def checkAxioms (env: Environment) (n: Name) (skipNames: List String): IO Unit:= do
  let (_,s):=(collect n skipNames).run env |>.run {}
  for a in s.axioms do
    if a ∉ AllowedAxioms then
      throw <| IO.userError s!"{a} is not in the allowed set of standard axioms"

/-
Check axioms in single-file verification mode.
Rejects any non-standard axiom other than `sorryAx`, which is left to two-file
target comparison where `<sorry_names>` specifies allowed sorried lemmas.
-/
def checkSingleFileAxioms (env : Environment) (n : Name) : IO Unit := do
  let (_, s) := (collect n []).run env |>.run {}
  for a in s.axioms do
    if a ∉ AllowedAxioms && a ≠ `sorryAx then
      throw <| IO.userError s!"{a} is not in the allowed set of standard axioms"

structure Info where
  name: Name
  constInfo: ConstantInfo
  axioms: Array Name
  --nonComputable: Bool
  deriving Inhabited

/-
Check if two theorems have the same name, levelParams, and type.
When allowNegation is true, also accepts the agent proving `¬ T`
(the type must be exactly `Not` applied to the target type).
-/
def equivThm (cinfo₁ cinfo₂ : ConstantInfo) (allowNegation : Bool := false) : Bool := Id.run do
  let .thmInfo tval₁ := cinfo₁ | false
  let .thmInfo tval₂ := cinfo₂ | false
  let nameMatch := tval₁.name == tval₂.name
    && tval₁.levelParams == tval₂.levelParams
    && tval₁.all == tval₂.all
  if !nameMatch then return false
  if tval₁.type == tval₂.type then return true
  if allowNegation then
    return tval₂.type == mkApp (Expr.const ``Not []) tval₁.type
  return false

/-
Check if two definitions have the same type and name.
If checkVal is true, then also check their values are the same
-/
def equivDefn (ctarget cnew : ConstantInfo)(checkVal:Bool:=false) : Bool := Id.run do
  let .defnInfo tval₁ := ctarget | false
  let .defnInfo tval₂ := cnew | false

  return tval₁.name == tval₂.name
    && tval₁.type == tval₂.type
    && tval₁.levelParams == tval₂.levelParams
    && tval₁.all == tval₂.all
    && tval₁.safety == tval₂.safety
    && (if checkVal then tval₁.value==tval₂.value else true)

/-
Check if two axioms have the same name, levelParams, type, and safety.
-/
def equivAxiom (ctarget cnew : ConstantInfo) : Bool := Id.run do
  let .axiomInfo aval₁ := ctarget | false
  let .axiomInfo aval₂ := cnew | false

  return aval₁.name == aval₂.name
    && aval₁.type == aval₂.type
    && aval₁.levelParams == aval₂.levelParams
    && aval₁.isUnsafe == aval₂.isUnsafe

/-
Check if two opaque declarations have the same name, levelParams, type, and safety.
If checkVal is true, then also check their values are the same.
-/
def equivOpaque (ctarget cnew : ConstantInfo) (checkVal : Bool := false) : Bool := Id.run do
  let .opaqueInfo oval₁ := ctarget | false
  let .opaqueInfo oval₂ := cnew | false

  return oval₁.name == oval₂.name
    && oval₁.type == oval₂.type
    && oval₁.levelParams == oval₂.levelParams
    && oval₁.all == oval₂.all
    && oval₁.isUnsafe == oval₂.isUnsafe
    && (if checkVal then oval₁.value == oval₂.value else true)

/-
Check whether a `.partial` definition in `mod.constants` structurally matches
the `._unsafe_rec` codegen auxiliary shape for a kernel-replayed `.safe` `def`
(or mutual group of `.safe` `def`s) in `env'.constants.map₂`, and only references
constants in `dv.all` or non-`unsafe` constants in `env'`.
In Lean 4, genuine recursive `partial def` declarations elaborate their logical
constant as `.opaqueInfo` rather than `.defnInfo (.safe)` and are rejected.
Note: this is a structural `.olean` check; it does not certify compiler provenance,
operational termination (e.g., for `partial_fixpoint`), or extensional equivalence
of the `.partial` body against the kernel definition.
-/
def matchesSafeUnsafeRecSignature (env' : Environment) (dv : DefinitionVal) : Bool :=
  match dv.name with
  | .str baseName "_unsafe_rec" =>
    match env'.constants.map₂.find? baseName with
    | some (.defnInfo baseDv) =>
      baseDv.safety == .safe
        && dv.type == baseDv.type
        && dv.levelParams == baseDv.levelParams
        && dv.all == baseDv.all.map (Name.str · "_unsafe_rec")
        && baseDv.all.all (fun bName =>
          match env'.constants.map₂.find? bName with
          | some (.defnInfo peerDv) => peerDv.safety == .safe
          | _ => false)
        && dv.value.getUsedConstants.all (fun c =>
          c ∈ dv.all || match env'.find? c with
            | some ci => !ci.isUnsafe
            | none => false)
    | _ => false
  | _ => false

def getLakeDirFromOlean (oleanFile : System.FilePath) : IO System.FilePath := do
  let mut dir := oleanFile.parent.get!
  while true do
    if (dir.fileName == "lean" && dir.parent.get!.fileName == "lib" && dir.parent.get!.parent.get!.fileName == "build"
        || dir.fileName == "lib" && dir.parent.get!.fileName == "build" && dir.parent.get!.parent.get!.fileName == ".lake") then
      return dir
    else if dir == "/" || dir.parent.isNone then
      throw <| IO.userError s!"could not find lakefile.lean for '{oleanFile}'"
    else
      dir := dir.parent.get!
  pure dir

def readBestModuleData (mFile : System.FilePath) : IO (ModuleData × Array CompactedRegion) := do
  let mut files := #[mFile]
  let privateFile := OLeanLevel.private.adjustFileName mFile
  if (← privateFile.pathExists) then
    files := files.push (OLeanLevel.server.adjustFileName mFile)
    files := files.push privateFile
  let parts ← readModuleDataParts files
  let some best := parts.back? | throw <| IO.userError s!"no module data found for '{mFile}'"
  return (best.1, parts.map Prod.snd)

unsafe def replayFile (mFile : System.FilePath)(targets: Array Info × Array Import :=(#[], #[])) (statementNames: List String := []) (allowNegation : Bool := false) (checkStandalone : Bool := false) : IO <| Array Info × Array Import := do
  let targetsearchpath: System.FilePath ← getLakeDirFromOlean mFile
  initSearchPath (← findSysroot) (System.SearchPath.parse targetsearchpath.toString)
  IO.println "------------------"
  IO.println s!"Replaying {mFile}"
  let sp ← searchPathRef.get
  IO.println s!"Search path {sp}"
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' does not exist"
  -- Keep the region handles live while replaying data backed by compacted `.olean` regions.
  let (mod, _regionHandles) ← readBestModuleData mFile
  -- Make sure target imports are subseteq of new imports
  for imp in targets.snd do
    let found := mod.imports.any fun m => m.module == imp.module && m.importAll == imp.importAll && m.isExported == imp.isExported
    if !found then
      throw <| IO.userError s!"{imp.module} is not imported in submission"
  --let (_, s) ← importModulesCore mod.imports
  --  |>.run (s := { moduleNameSet := ({} : NameHashSet) })
  --let env ← finalizeImport s #[] {} 0
  let env ← importModules mod.imports {} 0
  IO.println "Finished imports"
  let mut newConstants := {}
  let mut partialDefs : Array DefinitionVal := #[]
  for name in mod.constNames, ci in mod.constants do
    match ci with
    | .defnInfo dv =>
      if dv.safety == .unsafe then
        throw <| IO.userError s!"unsafe/partial function {name} detected"
      else if dv.safety == .partial then
        partialDefs := partialDefs.push dv
    | _ =>
      if ci.isUnsafe then
        throw <| IO.userError s!"unsafe {ci.kind} {name} detected"
    newConstants := newConstants.insert name ci
  let mut env' ← env.replay newConstants
  IO.println "Finished replay"
  for dv in partialDefs do
    if !matchesSafeUnsafeRecSignature env' dv then
      throw <| IO.userError s!"unsafe/partial function {dv.name} detected"
  --env' ← setImportedEntries env' #[mod]
  --env' ← finalizePersistentExtensions env' #[mod] {}
  let ctx:={fileName:="", fileMap:=default}
  let mut ret:Array Info:= #[]
  for (n,ci) in env'.constants.map₂  do
    if ci.kind ∈ ["theorem", "def", "axiom", "opaque"] then
      IO.println "---"
      IO.println ci.kind
      IO.println n
      IO.println <| ←  Prod.fst <$> (CoreM.toIO (MetaM.run' do ppExpr ci.type) ctx {env:=env'})
      if ci.kind=="def" then
        IO.println s!":= {ci.value!}"
      let (_,s):=(CollectAxioms.collect n).run env' |>.run {}
      IO.println s.axioms
      --let nc:=isNoncomputable env' n
      --IO.println s!"noncomputable: {nc}"
      ret:=ret.push ⟨ n,ci,s.axioms⟩
  let target_constants := targets.fst

  if target_constants.size>0 then
    for ⟨ n,ci,axs⟩ in target_constants do
      -- Skip auto-generated `theorem` and `def` constants (equation lemmas, proof
      -- auxiliaries, match splitters, etc.) whose existence and shape depend on the
      -- proof/definition strategy, not the mathematical content.  Target `axiom`
      -- and `opaque` declarations are never skipped so user declarations matching
      -- internal-detail naming conventions remain checked.
      if ci.kind ∈ ["theorem", "def"] && n.isInternalDetail then continue
      if let some ci':=env'.constants.map₂.find? n then
        if ci.kind ≠ ci'.kind then
          throw <| IO.userError s!"{ci'.kind} {n} is not the same kind as the requirement {ci.kind} {n}"
        if ci'.kind=="theorem" then
          if Not (equivThm ci ci' allowNegation) then
            throw <| IO.userError s!"theorem {n} does not have the same type as the requirement"
        if ci'.kind=="def" then
          if Not (equivDefn ci ci' (`sorryAx ∉ axs)) then
            throw <| IO.userError s!"definition {n} does not match the requirement"
          --if (¬ nc) && isNoncomputable env' n then
          --  throw <| IO.userError s!"definition {n} is noncomputable"
        if ci'.kind=="axiom" then
          if Not (equivAxiom ci ci') then
            throw <| IO.userError s!"axiom {n} does not match the requirement"
        if ci'.kind=="opaque" then
          if Not (equivOpaque ci ci' (`sorryAx ∉ axs)) then
            throw <| IO.userError s!"opaque {n} does not match the requirement"
        checkAxioms env' n statementNames
      else
        throw <| IO.userError s!"{n} not found in submission"
  else if checkStandalone then
    -- Deterministic priority between failure categories (non-internal local axioms,
    -- transitive non-standard axioms on other declarations, then remaining local axioms).
    for ⟨ n, ci, _ ⟩ in ret do
      if ci.kind == "axiom" && !n.isInternalDetail then
        throw <| IO.userError s!"custom axiom {n} is not allowed in single-file verification"
    for ⟨ n, ci, _ ⟩ in ret do
      if ci.kind != "axiom" then
        checkSingleFileAxioms env' n
    for ⟨ n, ci, _ ⟩ in ret do
      if ci.kind == "axiom" then
        throw <| IO.userError s!"custom axiom {n} is not allowed in single-file verification"
  --env'.freeRegions
  --_regionHandles.forM CompactedRegion.free
  return (ret, mod.imports)

/-
Takes two olean files, and checks whether the second file
implements the theorems and definitions specified in the first file.
First file (the target) may contain theorem / function signature with sorry in their bodies;
the second file is expected to fill them.
Uses Environment.replay to defend against manipulation of environment.
Checks the second file's theorems to make sure they only use the three standard axioms.
-/
private def usage := "Usage: safe_verify [--allow-negation] <target.olean> [<submission.olean>] [<sorry_names>]"

unsafe def main (args : List String) : IO UInt32 := do
  -- Flags must come before positional arguments
  let knownFlags := ["--allow-negation"]
  let flags := args.takeWhile (·.startsWith "--")
  let posArgs := args.drop flags.length
  for f in flags do
    if f ∉ knownFlags then
      throw <| IO.userError s!"unknown flag '{f}'. Known flags: {knownFlags}\n{usage}"
  let allowNegation := "--allow-negation" ∈ flags
  if posArgs.length < 1 then
    throw <| IO.userError s!"not enough arguments.\n{usage}"
  if posArgs.length > 3 then
    throw <| IO.userError s!"too many arguments.\n{usage}"
  let targf:System.FilePath := posArgs[0]!
  if posArgs.length < 2 then
    let task ← IO.asTask (replayFile targf (checkStandalone := true))
    if let .error e:=task.get then
      (← IO.getStdout).flush
      (← IO.getStderr).flush
      IO.eprintln s!"found a problem in {targf}"
      throw e
    IO.println "Finished with no errors."
    return 0
  let submf:System.FilePath := posArgs[1]!
  let targInfo ← replayFile targf
  let allowedSorryNames := (posArgs.getD 2 "").splitOn ","
  let task ← IO.asTask (replayFile submf targInfo allowedSorryNames allowNegation)
  if let .error e:=task.get then
    (← IO.getStdout).flush
    (← IO.getStderr).flush
    IO.eprintln s!"found a problem in {submf}"
    throw e
  IO.println s!"Finished with no errors."
  return 0
