module

@[expose] public section

theorem foo_fact_public : 1 + 1 < 3 := by
  simp

def foo_def_public : Subtype (fun x : Prod Nat Nat => x.1 < x.2) :=
  Subtype.mk (1 + 1, 3) foo_fact_public

theorem foo_thm_public : foo_def_public.val = (2, 3) := by
  rfl
