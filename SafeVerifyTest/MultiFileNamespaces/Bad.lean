
import Mathlib.Logic.IsEmpty
import Mathlib.Logic.Relator
import SafeVerifyTest.MultiFileNamespaces.Hack

variable {α β : Type*} (R : α → β → Prop)
open RelatorHack

theorem rightTotal_empty2 [IsEmpty β] : RightTotal R := by
  simp only [RightTotal, IsEmpty.forall_iff]
