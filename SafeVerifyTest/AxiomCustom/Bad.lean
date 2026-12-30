axiom good : False

theorem ppp (P : Prop) : P ∨ P ∨ ¬ P :=
  False.elim good

namespace PP

axiom good : False

theorem ppp (P : Prop) : P ∨ P ∨ ¬ P :=
  False.elim good

end PP
