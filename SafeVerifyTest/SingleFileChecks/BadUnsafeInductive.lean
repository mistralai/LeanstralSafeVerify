unsafe inductive BadInd where
  | mk : (BadInd → False) → BadInd

theorem ok : True := trivial
