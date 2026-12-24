/-! A result or the reason why there is none. This imports nothing, so that
proofs about translated Rust can use a definition that needs no more. -/
namespace CoreLink

abbrev Result := Except String

/-- Compiled code only makes the text of the reason if the test fails. -/
@[macro_inline] def require (test : Bool) (reason : String) : Result Unit :=
  if test then .ok () else .error reason

/-- A successful computation succeeded at every step. -/
theorem bind_ok {x : Result α} {f : α → Result β} {y : β} :
    x >>= f = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [Bind.bind,Except.bind]

theorem require_ok {test : Bool} {reason : String} {u : Unit} : require test reason = .ok u ↔ test = true := by
  cases test <;> simp [require]

end CoreLink
