import DynScriptParse

/-! Closed conditions of library ASSERTs. Stay in the common range of signed and unsigned
64-bit arithmetic, including intermediate results. In particular a subtraction that would
wrap, or an undefined operation in either operand of a logical operator, has no answer. -/
namespace LinkReference.Assertion
open Relr.Dynamic.Script

def numeral (s : String) : Option Nat := do
  if let some rest := s.dropPrefix? "0x" then
    guard (!rest.isEmpty)
    rest.toString.toList.foldlM (fun n c => do
      if c.isDigit then return 16*n + (c.toNat - 48)
      if 'a' ≤ c && c ≤ 'f' then return 16*n + (c.toNat - 87)
      if 'A' ≤ c && c ≤ 'F' then return 16*n + (c.toNat - 55)
      none) 0
  else
    guard (s == "0" || !s.startsWith "0")
    s.toNat?

def bit (b : Bool) : Nat := if b then 1 else 0

/-- A partial arithmetic operation. No implicit value for an unknown spelling. -/
def binary (op : String) (x y : Nat) : Option Nat :=
  match op with
  | "+" => some (x+y)
  | "-" => if y ≤ x then some (x-y) else none
  | "*" => some (x*y)
  | "/" => if y = 0 then none else some (x/y)
  | "%" => if y = 0 then none else some (x%y)
  | "==" => some (bit (x == y))
  | "!=" => some (bit (x != y))
  | "<" => some (bit (x < y))
  | ">" => some (bit (x > y))
  | "<=" => some (bit (x ≤ y))
  | ">=" => some (bit (x ≥ y))
  | "&&" => some (bit (x != 0 && y != 0))
  | "||" => some (bit (x != 0 || y != 0))
  | _ => none

def bounded (n : Nat) : Option Nat := if n < 2^63 then some n else none

def eval : Tree → Option Nat
  | .atom s => numeral s >>= bounded
  | .call fn a => if fn = "" then eval a else none
  | .infixOp op a b => do binary op (← eval a) (← eval b) >>= bounded
  | _ => none

/-- Derivations require a value for every leaf and a representable result at every node. -/
inductive Value : Tree → Nat → Prop where
  | number {s n} : numeral s = some n → n < 2^63 → Value (.atom s) n
  | parens {a n} : Value a n → Value (.call "" a) n
  | operation {op a b x y n} : Value a x → Value b y → binary op x y = some n →
      n < 2^63 → Value (.infixOp op a b) n

theorem bounded_iff {n v} : bounded n = some v ↔ n = v ∧ v < 2^63 := by
  unfold bounded
  split <;> simp_all <;> omega

theorem eval_iff {a n} : eval a = some n ↔ Value a n := by
  constructor
  · induction a generalizing n with
    | atom s =>
      simp only [eval,bind_ok,bounded_iff]
      rintro ⟨_,h,rfl,b⟩
      exact .number h b
    | call fn a ih =>
      intro h
      rw [eval] at h
      split at h
      · subst fn; exact .parens (ih h)
      · contradiction
    | infixOp op a b ha hb =>
      simp only [eval,bind_ok,bounded_iff]
      rintro ⟨_,l,_,r,_,o,rfl,b⟩
      exact .operation (ha l) (hb r) o b
    | _ => simp [eval]
  · intro h
    induction h with
    | number h b => simp [eval,h,bounded,b]
    | parens _ ih => exact ih
    | operation _ _ h b l r => simp [eval,l,r,h,bounded,b]

def condition (ts : Words) : Option Bool := do
  let t ← expression ts
  return (← eval t) != 0

/-- The parser consumed exactly these tokens. Both truth and falsity have to be justified. -/
theorem checked {ts holds} (h : condition ts = some holds) :
    ∃ t n, expression ts = some t ∧ t.render = ts ∧ Value t n ∧ (holds = true ↔ n ≠ 0) := by
  simp only [condition,bind_ok,Option.pure_def,Option.some.injEq] at h
  obtain ⟨t,p,n,e,rfl⟩ := h
  exact ⟨t,n,p,faithful (ts.length+1) p,eval_iff.mp e,by simp⟩

end LinkReference.Assertion
