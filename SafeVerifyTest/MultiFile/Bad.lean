import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Tactic.Spread
import Mathlib.Util.AssertExists
import Mathlib.Tactic.StacksAttribute
import SafeVerifyTest.MultiFile.Hack
universe u v
variable {α : Type u} {R : Type v}
open Function
-- New theorem
theorem left_distributed [Mul R] [Add R] [LeftDistribClass R] (a b c : R) :
    a * a = a := by
    symm
    apply LeftDistribClass.left_distrib a b c
