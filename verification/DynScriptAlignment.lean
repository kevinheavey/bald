import DynScriptLoad

/-! An output alignment follows the colon and any AT expression.
It changes both placement and the section alignment queried by ALIGNOF. -/
namespace Relr.Dynamic.Script

/-- The last top-level colon separates the address from the attributes.
Nested conditionals in AT and ALIGN do not introduce new delimiters. -/
private def delimiter (s : Nat × Option Nat) (t : Nat × String) :=
  match t.2 with
  | "(" => (s.1+1,s.2)
  | ")" => (s.1-1,s.2)
  | ":" => (s.1,if s.1 == 0 then some t.1 else s.2)
  | _ => s

private def qualifier (name : String) (ts : Words) : Option (Option Tree × Words) := do
  if let op::"("::tail := ts then
    if op == name then
      let p ← argument tail
      return (some (← expression p.left),p.right)
  return (none,ts)

def outputPrefix (ts : Words) : Option (Words × Option Tree × Option Tree) := do
  let i ← (ts.indexed.foldl delimiter (0,none)).2
  let p ← cut ts i
  let (load,rest) ← qualifier "AT" p.right
  let (minimum,rest) ← qualifier "ALIGN" rest
  guard (p.op == ":" && rest.isEmpty)
  return (p.left.reverse,load,minimum)

def ceilLog (n : Nat) := if n ≤ 1 then 0 else (n-1).log2 + 1

theorem least_power (n : Nat) :
    n ≤ 2^ceilLog n ∧ ∀ k : Nat, n ≤ 2^k → ceilLog n ≤ k := by
  unfold ceilLog
  split
  · simp_all
  · constructor
    · have := Nat.lt_log2_self (n := n-1)
      omega
    · intro k bound
      exact (Nat.log2_lt (by omega : n-1 ≠ 0)).mpr (by omega)

/-- GNU rounds up to the next power of two. LLD accepts zero or
an exact power of two. Keep the result representable in ELF64. -/
def exponent (e : Env) (c : Command) : Option Nat := do
  let some t := c.minimum | return 0
  let n := (publish e (← eval e t)).1
  let k := ceilLog n
  guard (k < 64 && (!e.lld || n == 0 || n == 2^k))
  return k

theorem requested {e k t} {c : Command} (attr : c.minimum = some t) (ok : exponent e c = some k) :
    ∃ v, eval e t = some v ∧ k < 64 ∧ (publish e v).1 ≤ 2^k ∧
      ∀ i : Nat, (publish e v).1 ≤ 2^i → k ≤ i := by
  simp only [exponent,attr] at ok
  obtain ⟨v,value,ok⟩ := bind_ok.mp ok
  obtain ⟨_,h,ok⟩ := bind_ok.mp ok
  cases ok
  exact ⟨v,value,of_decide_eq_true ((Bool.and_eq_true ..).mp (guard_ok h)).1,least_power _⟩

def position (e : Env) (c : Command) (al k : Nat) : Option Nat := do
  let some t := c.address | suggested e c al
  let addr := (publish e (← eval e t)).1
  return if e.lld then addr else Place.Mir.up addr (2^k)

end Relr.Dynamic.Script
