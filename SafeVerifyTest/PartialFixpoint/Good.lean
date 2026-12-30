-- `partial_fixpoint` produces a kernel-safe `Lean.Order.fix` definition
-- (logically sound, though not operationally terminating on all inputs).
def pfZero (n : Nat) : Option Nat :=
  if n = 0 then some 0 else pfZero (n - 1)
partial_fixpoint

theorem pfZero_zero : pfZero 0 = some 0 := by
  unfold pfZero
  rfl
