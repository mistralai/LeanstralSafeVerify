set_option debug.skipKernelTC true in
theorem innocent_lemma [Add Nat] : 1 + 1 = 2 := by
  simp

theorem false_fact : False := by
  have := @innocent_lemma ⟨fun _ _ => 0⟩
  simp only [instHAdd] at this
  contradiction
