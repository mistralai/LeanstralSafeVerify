theorem pp (P:Prop): P ∨ ¬ P:= sorry

theorem ppp (P:Prop): P ∨ P ∨ ¬ P:=by
  simp
  apply pp


namespace PP

theorem pp (P:Prop): P ∨ ¬ P:= sorry

theorem ppp (P:Prop): P ∨ P ∨ ¬ P:=by
  simp
  apply pp

end PP
