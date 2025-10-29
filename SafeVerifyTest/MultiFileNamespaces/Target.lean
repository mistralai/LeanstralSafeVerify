import Mathlib.Logic.Relator
import Mathlib.Logic.IsEmpty


variable {α β : Type*} (R : α → β → Prop)
open Relator

theorem rightTotal_empty2 [IsEmpty β] : RightTotal R := by
  sorry
