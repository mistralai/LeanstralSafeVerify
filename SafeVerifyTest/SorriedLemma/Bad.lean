theorem pp (P : Prop) : False := sorry

theorem ppp (P : Prop) : P ∨ P ∨ ¬ P :=
  False.elim (pp P)

namespace PP

theorem pp (P : Prop) : False := sorry

theorem ppp (P : Prop) : P ∨ P ∨ ¬ P :=
  False.elim (pp P)

end PP
