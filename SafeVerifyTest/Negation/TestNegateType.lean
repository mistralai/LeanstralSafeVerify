/-
Unit tests for negation checking.

The only accepted negation form is `¬ T` (i.e., `Not` applied to the target type).
Uses structural equality (==), not isDefEq.
-/
import Main
open Lean Meta

private def checkAccepted (name : String) (target agent : Expr) : MetaM Unit := do
  if agent == mkApp (Expr.const ``Not []) target then
    IO.println s!"  PASS: {name}"
  else
    let targetPP ← ppExpr target
    let agentPP ← ppExpr agent
    throwError "FAIL: {name}\n  target: {targetPP}\n  agent:  {agentPP}"

private def checkRejected (name : String) (target agent : Expr) : MetaM Unit := do
  if agent == mkApp (Expr.const ``Not []) target then
    let targetPP ← ppExpr target
    let agentPP ← ppExpr agent
    throwError "FAIL (should reject): {name}\n  target: {targetPP}\n  agent:  {agentPP}"
  IO.println s!"  PASS (rejected): {name}"

-- ============================================================
-- acceptance: ¬ T form
-- ============================================================

axiom t1_target : 2 + 2 = 5
axiom t1_neg : ¬ (2 + 2 = 5)

#eval show MetaM Unit from do
  IO.println "--- bare prop ---"
  let env ← getEnv
  checkAccepted "¬(2+2=5)" (env.find? ``t1_target).get!.type (env.find? ``t1_neg).get!.type

axiom t2_target : ∀ (n : Nat), n + 0 = n + 1
axiom t2_neg : ¬ (∀ (n : Nat), n + 0 = n + 1)

#eval show MetaM Unit from do
  IO.println "--- single ∀ ---"
  let env ← getEnv
  checkAccepted "¬∀ n, P" (env.find? ``t2_target).get!.type (env.find? ``t2_neg).get!.type

axiom t3_target : ∀ (a b c : Nat), a > 0 → b > 0 → a + b + c = c + b + a
axiom t3_neg : ¬ (∀ (a b c : Nat), a > 0 → b > 0 → a + b + c = c + b + a)

#eval show MetaM Unit from do
  IO.println "--- multi ∀ + hypotheses ---"
  let env ← getEnv
  checkAccepted "¬∀ a b c, h₁ → h₂ → P" (env.find? ``t3_target).get!.type (env.find? ``t3_neg).get!.type

axiom t4_target : ∀ {N : Nat}, N > 9 → ¬ (7 ∣ N) → N = 42
axiom t4_neg : ¬ (∀ {N : Nat}, N > 9 → ¬ (7 ∣ N) → N = 42)

#eval show MetaM Unit from do
  IO.println "--- implicit binder (number_theory) ---"
  let env ← getEnv
  checkAccepted "¬∀ {N}, P" (env.find? ``t4_target).get!.type (env.find? ``t4_neg).get!.type

axiom t5_target : ∀ (a b c : Nat), a > 0 → b > 0 → c > 0 → a * b * c > 0
axiom t5_neg : ¬ (∀ (a b c : Nat), a > 0 → b > 0 → c > 0 → a * b * c > 0)

#eval show MetaM Unit from do
  IO.println "--- explicit args (algebra) ---"
  let env ← getEnv
  checkAccepted "¬∀ a b c, ..." (env.find? ``t5_target).get!.type (env.find? ``t5_neg).get!.type

axiom t6_target : ∀ (α : Type) (a : α), a = a
axiom t6_neg : ¬ (∀ (α : Type) (a : α), a = a)

#eval show MetaM Unit from do
  IO.println "--- universe-polymorphic ---"
  let env ← getEnv
  checkAccepted "¬∀ α a, a=a" (env.find? ``t6_target).get!.type (env.find? ``t6_neg).get!.type

-- ============================================================
-- bare prop with def in scope (Jason's baz example)
-- ============================================================

def baz_foo : Nat := 25
axiom t10_target : baz_foo = 24
axiom t10_neg : ¬ (baz_foo = 24)

#eval show MetaM Unit from do
  IO.println "--- bare prop with def in scope ---"
  let env ← getEnv
  checkAccepted "¬(foo = 24)" (env.find? ``t10_target).get!.type (env.find? ``t10_neg).get!.type

-- ============================================================
-- variable (must be inlined into ∀)
-- ============================================================

section
variable (x : Nat)
axiom t11_target : x ∣ x ∨ x = 1
end
axiom t11_neg : ¬ ∀ (x : Nat), x ∣ x ∨ x = 1

#eval show MetaM Unit from do
  IO.println "--- variable inlined into ∀ ---"
  let env ← getEnv
  checkAccepted "variable → ¬∀" (env.find? ``t11_target).get!.type (env.find? ``t11_neg).get!.type

-- ============================================================
-- open Nat (both sides)
-- ============================================================

open Nat in
axiom t12_target : ∀ (n m : Nat), (gcd n n) = (gcd m m)
axiom t12_neg : ¬ ∀ (n m : Nat), (Nat.gcd n n) = (Nat.gcd m m)
open Nat in
axiom t12_neg_open : ¬ ∀ (n m : Nat), (gcd n n) = (gcd m m)

#eval show MetaM Unit from do
  IO.println "--- open Nat (qualified negation) ---"
  let env ← getEnv
  checkAccepted "open target, qualified neg" (env.find? ``t12_target).get!.type (env.find? ``t12_neg).get!.type

#eval show MetaM Unit from do
  IO.println "--- open Nat (open negation) ---"
  let env ← getEnv
  checkAccepted "open target, open neg" (env.find? ``t12_target).get!.type (env.find? ``t12_neg_open).get!.type

-- ============================================================
-- variable x / x (Jason's division example)
-- ============================================================

section
variable (x : Nat)
axiom t13_target : x / x = 1
end
axiom t13_neg : ¬ ∀ (x : Nat), x / x = 1

#eval show MetaM Unit from do
  IO.println "--- variable x / x ---"
  let env ← getEnv
  checkAccepted "variable div" (env.find? ``t13_target).get!.type (env.find? ``t13_neg).get!.type

-- ============================================================
-- rejections
-- ============================================================

#eval show MetaM Unit from do
  IO.println "--- rejection: original type ---"
  let env ← getEnv
  checkRejected "original type" (env.find? ``t2_target).get!.type (env.find? ``t2_target).get!.type

axiom t7_target : ∀ (n : Nat), n + 0 = n
axiom t7_wrong : ¬ (∀ (n : Nat), n + 1 = n)

#eval show MetaM Unit from do
  IO.println "--- rejection: negation of different statement ---"
  let env ← getEnv
  checkRejected "¬(different stmt)" (env.find? ``t7_target).get!.type (env.find? ``t7_wrong).get!.type

axiom t8_target : ∀ (n : Nat), n + 0 = n + 1
axiom t8_exists : ∃ (n : Nat), ¬ (n + 0 = n + 1)

#eval show MetaM Unit from do
  IO.println "--- rejection: ∃ form ---"
  let env ← getEnv
  checkRejected "∃ form" (env.find? ``t8_target).get!.type (env.find? ``t8_exists).get!.type

axiom t9_target : ∀ (n : Nat), n = n
axiom t9_arrow_false : (∀ (n : Nat), n = n) → False

#eval show MetaM Unit from do
  IO.println "--- rejection: T → False (must use ¬) ---"
  let env ← getEnv
  checkRejected "T → False" (env.find? ``t9_target).get!.type (env.find? ``t9_arrow_false).get!.type
