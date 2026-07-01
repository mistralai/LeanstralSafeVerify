-- Agent proves foo directly without as_aux_lemma, so no auxiliary
-- theorem foo._proof_1_1 is generated.
theorem foo (n : Nat) : (n + 1) - 1 = n := by
  omega
