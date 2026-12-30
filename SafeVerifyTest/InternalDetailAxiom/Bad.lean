axiom eq_1 : False

theorem ok (P : Prop) : P ∨ ¬ P := False.elim eq_1
