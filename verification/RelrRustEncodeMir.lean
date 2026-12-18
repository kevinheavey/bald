-- Standalone contract for the Lean 4.12 history proofs. See scripts/check-relr-aeneas.sh.
namespace Relr.RustEncode.Mir

def ctz (x : Nat) := ((List.range 64).find? (fun i => x.testBit i)).getD 64

abbrev Window := Nat × Nat
abbrev Cursor := List Nat × Nat

inductive Step where
  | done : List Nat → Step
  | emit : Nat → Window → List Nat → Step


def bound (w : Nat) :=
  if w = 4 then 31 else 63

def get (x : Nat) :=
  x

def advance (w c n : Nat) :=
  ((c + ((n * w) % 2^64)) % 2^64)

def bitmap (w c x m : Nat) : Bool × Nat :=
  if ((BitVec.rotateRight (BitVec.ofNat 64 x - BitVec.ofNat 64 (get c)) (ctz w)).toNat ≥ (bound w)) then
    (false, m)
  else
    (true, (m ||| ((1 <<< ((BitVec.rotateRight (BitVec.ofNat 64 x - BitVec.ofNat 64 (get c)) (ctz w)).toNat % 64)) % 2^64)))

def pending (m : Nat) : Option Nat :=
  (if m = 0 then none else some m)

def word (m : Nat) :=
  (((m <<< (1 % 64)) % 2^64) ||| 1)

def fresh (c : Nat) : Window :=
  (c, 0)

def insert (w c x m i : Nat) : Bool × Nat × Nat :=
  let (accepted, updated) := bitmap w c x m
  if accepted then
    (true, updated, ((i + 1) % 2^64))
  else
    (false, updated, i)

def flush (w c m : Nat) : Option Nat × Window :=
  match (pending m) with
  | some v =>
    ((some (word v)), (fresh (advance w c (bound w))))
  | none =>
    (none, (c, m))

def addresses (xs : List Nat) :=
  xs

def read (xs : List Nat) (i : Nat) :=
  (addresses xs)[i]?

def size (xs : List Nat) :=
  (addresses xs).length

def index (xs : List Nat) (i : Nat) : Option Nat :=
  if (i < (addresses xs).length) then
    (addresses xs)[i]?
  else none

def increment (i : Nat) :=
  ((i + 1) % 2^64)

def duplicate (x : Nat) (v : Option Nat) (i : Nat) : Option Nat :=
  (if (v = (some x)) then some (increment i) else none)

def dupStep (xs : List Nat) (x i : Nat) : Bool × Nat :=
  match (duplicate (get x) (read xs i) i) with
  | some j =>
    (true, j)
  | none =>
    (false, i)

def skipLoop (xs : List Nat) (x : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    let (again, j) := dupStep xs x i
    if again then skipLoop xs x fuel j else some j

def afterLiteral (xs : List Nat) (x i : Nat) :=
  skipLoop xs x (xs.length + 1) ((i + 1) % 2^64)

def pair (w : Nat) (xs : List Nat) (c m i : Nat) : Bool × Nat × Nat :=
  match (read xs i) with
  | some v_4 =>
    let (r_9, r_9m, r_9i) := insert w c v_4 m i
    if r_9 then
      match (read xs r_9i) with
      | some v_11 =>
        let (r_15, r_15m, r_15i) := insert w c v_11 r_9m r_9i
        if r_15 then
          (true, r_15m, r_15i)
        else
          (false, r_15m, r_15i)
      | none =>
        (false, r_9m, r_9i)
    else
      (false, r_9m, r_9i)
  | none =>
    (false, m, i)

def fillLoop (w : Nat) (xs : List Nat) (c : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, m, i =>
    let (again, mask, j) := pair w xs c m i
    if again then fillLoop w xs c fuel mask j else some (mask, j)

def assertValue : Nat :=
  0

def even (x : Nat) : Option Nat :=
  if ((x &&& 1) = assertValue) then
    some x
  else
    none

def literal (w : Nat) (xs : List Nat) (i : Nat) : Option (Nat × Nat × Window) :=
  do
    let l_4 ← index xs i
    let l_6 ← even l_4
    let l_7 ← afterLiteral xs l_6 i
    return (l_6, l_7, (fresh (advance w l_6 1)))

def initCursor (xs : List Nat) : Cursor :=
  (xs, 0)

def takeLiteral (w : Nat) (xs : List Nat) (i : Nat) : Option (Option (Nat × Window) × Nat) :=
  do
    if (i ≥ (size xs)) then
      return (none, i)
    else
      let (val, next, win) ← literal w xs i
      return ((some (val, win)), next)

def fill (w : Nat) (xs : List Nat) (c m i : Nat) : Option (Nat × Nat) :=
  do
    let (updated, next) ← fillLoop w xs c (xs.length + 1) m i
    return (updated, next)

def outer (w : Nat) (xs : List Nat) (i : Nat) (acc : List Nat) : Option Step :=
  do
    let (taken, j) ← takeLiteral w xs i
    match taken with
    | some (x, win) =>
      return .emit j win ((get x) :: acc)
    | none =>
      return .done acc.reverse

def inner (w : Nat) (xs : List Nat) (c m i : Nat) (acc : List Nat) : Option Step :=
  do
    let (mask, next) ← fill w xs c m i
    let (pendingWord, win) := flush w c mask
    match pendingWord with
    | some v =>
      return .emit next win (v :: acc)
    | none =>
      outer w xs next acc

def execute (w : Nat) (xs : List Nat) : Nat → Option Window → Nat → List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, cur, i, acc =>
    let result := match cur with
      | none => outer w xs i acc
      | some (c, m) => inner w xs c m i acc
    match result with
    | none => none
    | some (.done out) => some out
    | some (.emit j win out) => execute w xs fuel (some win) j out

def run (w : Nat) (xs : List Nat) : Option (List Nat) :=
  let initial := (initCursor xs)
  execute w initial.1 (initial.1.length + 1) none initial.2 ([] : List Nat)

def sortedSites (sort : List Nat → List Nat) (xs : List Nat) : List Nat :=
  (sort xs)

def encode (sort : List Nat → List Nat) (w : Nat) (xs : List Nat) : List Nat × Option (List Nat) :=
  if w = 4 then
    ((sortedSites sort xs), (run 4 (sortedSites sort xs)))
  else
    ((sortedSites sort xs), (run 8 (sortedSites sort xs)))

end Relr.RustEncode.Mir
