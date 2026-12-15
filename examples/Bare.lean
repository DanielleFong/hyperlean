inductive Bare : Prop → Prop where
  | step (p : Prop) (h : Bare (let x := p; x)) : Bare p
