theorem neg_test : ¬ ∀ (n : Nat), n + 0 = n + 1 := by
  intro h
  have := h 0
  simp at this
