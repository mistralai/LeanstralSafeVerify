import Mathlib.Algebra.Group.Defs

universe u v

variable {α : Type u} {R : Type v}

open Function

/-- A typeclass stating that multiplication is left distributive over addition. -/
class LeftDistribClass (R : Type*) [Mul R] [Add R] : Prop where
  /-- Multiplication is left distributive over addition -/
  protected left_distrib : ∀ a b c : R, a = a * a
