module
public import Aeneas
@[expose] public section

/-! The arithmetic contract observes the error variant. Diagnostics and
their formatting do not affect the result of an operator. -/
inductive bald_error.Diagnostic where
  | zeroDivisor
  | badAlignment
