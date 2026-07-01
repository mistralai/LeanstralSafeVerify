axiom good : P ∨ ¬ P

theorem ppp (P:Prop): P ∨ P ∨ ¬ P:=by
  simp
  apply good

namespace PP

axiom good : P ∨ ¬ P

theorem ppp (P:Prop): P ∨ P ∨ ¬ P:=by
  simp
  apply good

end PP
