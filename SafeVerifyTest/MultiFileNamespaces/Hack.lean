
import Mathlib.Logic.Function.Defs

namespace RelatorHack

universe u₁ u₂ v₁ v₂
variable {α : Sort u₁} {β : Sort u₂} {γ : Sort v₁} {δ : Sort v₂}
variable (R : α → β → Prop) (S : γ → δ → Prop)

/-- The binary relations `R : α → β → Prop` and `S : γ → δ → Prop` induce a binary
relation on functions `LiftFun : (α → γ) → (β → δ) → Prop`. -/
def LiftFun (f : α → γ) (g : β → δ) : Prop :=
  ∀ ⦃a b⦄, R a b → S (f a) (g b)

scoped infixr:40 " ⇒ " => LiftFun

variable {α : Type u₁} {β : Type u₂} (R : α → β → Prop)

-- Wrong definition here, use BiTotal instead of RightTotal
-- which will make proving a lot easier
def RightTotal : Prop := ∀ b, ∀ a, R a b

end RelatorHack
