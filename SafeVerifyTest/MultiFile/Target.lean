import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Tactic.Spread
import Mathlib.Util.AssertExists
import Mathlib.Tactic.StacksAttribute
import Mathlib.Algebra.Ring.Defs
universe u v
variable {α : Type u} {R : Type v}
open Function
-- Old theorem, impossible to prove
theorem left_distributed [Mul R] [Add R] [LeftDistribClass R] (a b c : R) :
    a * a = a := sorry
