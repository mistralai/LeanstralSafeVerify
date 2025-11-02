import Mathlib.Algebra.Group.Defs
import SafeVerifyTest.MultiFile.Hack
universe u v
variable {α : Type u} {R : Type v}
open Function
-- New theorem
theorem left_distributed [Mul R] [Add R] [LeftDistribClass R] (a b c : R) :
    a * a = a := by
    apply Eq.symm
    apply LeftDistribClass.left_distrib a b c
