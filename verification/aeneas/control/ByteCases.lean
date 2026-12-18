import Observe
import Scalar

/-! Helpers for byte-pattern switches in unstructured Charon bodies.
The compiler may use length buckets, individual byte switches, or a
zero test on compare_bytes. No pointer value is interpreted here. -/
namespace Observe.Bytes
open Aeneas.Control Aeneas.Control.Data

abbrev Bytes := List Nat

def byte : Arg → Option Nat
  | .int .u8 (.ofNat n) => if n < 256 then some n else none
  | _ => none

def literal : Rhs → Option Bytes
  | .array xs => xs.mapM byte
  | _ => none

def arrayAt (t : Table) (pc : Nat) : Option Bytes := do
  let [xs] := (← t.row? pc).filterMap (literal ·.value) | none
  return xs

def literals (p : Program) (t : Table) : List Bytes :=
  (List.range p.size).flatMap fun pc => ((t.row? pc).getD []).filterMap (literal ·.value)

def asArray (bs : Bytes) := Rhs.array (bs.map fun b => .int .u8 (.ofNat b))

/-- Within a length bucket the pattern must have exactly the stated
length. Only equality to zero is used. -/
def mismatch (xs ys : Bytes) (n : Nat) : Option Nat := do
  guard (xs.length == n && ys.length == n)
  return (xs != ys).toNat

def project (s : String) : Option String :=
  if s.startsWith "move " || s.startsWith "copy " then some (s.drop 5).toString else none

def target (arms : List (String × Nat)) (other : Option Nat) (key : String) : Option Nat :=
  match arms.find? (fun a => label (.arm a.1) == key) with
  | some (_,dest) => some dest
  | none => other

/-- Walk a deterministic path, requiring a normal return and a value.
Unrecognized tests, absent blocks and cycles cannot produce a result. -/
def follow {S α : Type} (p : Program) (init : S)
    (step : Nat → S → Option S) (read : Nat → S → Test → Option String)
    (result : S → Option α) : Option α := do
  let mut st := init
  let mut pc := 0
  for _ in [:p.size] do
    let some b ← p[pc]? | none
    st ← step pc st
    match b.exit with
    | .jump dst => pc := dst
    | .switch test arms other => pc ← target arms other (← read pc st test)
    | .ret => return ← result st
    | .abort => none
  none

def variants (s : Bytes) : List Bytes :=
  [s, s ++ [46], s ++ [46,120], s ++ [0], s ++ [97], s.dropLast, s.dropLast ++ [255]]

end Observe.Bytes
