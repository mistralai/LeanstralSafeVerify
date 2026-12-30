inductive Color where
  | red
  | green

def countdown : Nat → Nat
  | 0 => 0
  | n + 1 => countdown n

def half (n : Nat) : Nat :=
  if h : n < 2 then 0 else 1 + half (n - 2)
termination_by n

mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n

  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

theorem ok_thm (n : Nat) : n + 0 = n := Nat.add_zero n

theorem em_thm (P : Prop) : P ∨ ¬ P := Classical.em P
