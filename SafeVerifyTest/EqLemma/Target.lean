-- Target proves foo using as_aux_lemma, which generates an auxiliary
-- theorem foo._proof_1_1 (an internal detail constant).
-- The agent's proof may not generate this auxiliary, so the checker
-- must skip internal detail constants in the comparison.
theorem foo (n : Nat) : (n + 1) - 1 = n := by
  as_aux_lemma => simp
