-- Standalone contract for the Lean 4.12 history proofs. See scripts/check-relr-aeneas.sh.
import RelrStore
namespace Relr.RustEmit.Mir
open Store

structure Table where
  offset : Nat
  width : Nat
  count : Nat
  slots : Nat
  deriving DecidableEq, Repr

def add? (x y : Nat) := if x+y < 2^64 then some (x+y) else none

abbrev Span := Nat × Nat

def slice (limit : Nat) (r : Span) : Option Span :=
  if r.1 ≤ r.2 ∧ r.2 ≤ limit then some r else none

def takeBytes (xs : List Nat) (n : Nat) : Option (List Nat) :=
  if n ≤ xs.length then some (xs.take n) else none

def copyBytes (r : Span) (bs : List Nat) : Option Write :=
  if bs.length = r.2 - r.1 then some ⟨r.1, bs⟩ else none

inductive Transition where
  | stop : List Write → Transition
  | again : Nat → List Write → Transition

def checked (offset room width count limit : Nat) : Option Table :=
  match (some offset) with
  | some off =>
    match (some room) with
    | some bytes =>
      if (width = 0) then none
      else
        if (bytes % width = 0) then
          if (count > (bytes / width)) then
            none
          else
            match (add? off bytes) with
            | some last =>
              if (last > limit) then
                none
              else
                (some ⟨off, width, count, (bytes / width)⟩)
            | none =>
              none
        else
          none
    | none =>
      none
  | none =>
    none

def slot (limit : Nat) (r : Span) : Option Span :=
  slice limit r

def wordAt (data : List Nat) (i : Nat) : Option Nat :=
  if (i < data.length) then
    data[i]?
  else none

def range (t : Table) (i : Nat) : Span :=
  (((t.offset + ((i * t.width) % 2^64)) % 2^64), ((((t.offset + ((i * t.width) % 2^64)) % 2^64) + t.width) % 2^64))

def issue (t : Table) (target : Span) (i : Nat) (data : List Nat) : Option Write := do
  if (i < t.count) then
    let value ← wordAt data i
    let part ← takeBytes (octets 8 value) t.width
    copyBytes target part
  else
    let part ← takeBytes (octets 8 1) t.width
    copyBytes target part

def step (t : Table) (limit : Nat) (data : List Nat) (n i : Nat)
    (acc : List Write) : Option Transition := do
  if (i < n) then
    let target ← slot limit (range t i)
    let command ← issue t target i data
    return .again ((i + 1) % 2^64) (command :: acc)
  else
    return .stop acc.reverse

def loop (t : Table) (limit : Nat) (data : List Nat) :
    Nat → Nat → Nat → List Write → Option (List Write)
  | 0, _, _, _ => none
  | k+1, n, i, acc =>
    match step t limit data n i acc with
    | none => none
    | some (.stop log) => some log
    | some (.again j next) => loop t limit data k n j next

def write (t : Table) (limit : Nat) (data : List Nat) : Option (List Write) :=
  loop t limit data (t.slots + 1) t.slots 0 ([] : List Write)

def writeRelr (width limit : Nat) (selected : Option (Bool × Nat × Nat))
    (payload : Option (List Nat)) : Option (List Write) :=
  match selected with
  | some (nobits, offset, bytes) =>
    if nobits then
      some []
    else
      match payload with
      | some data =>
        match checked offset bytes width data.length limit with
        | some table =>
          write table limit data
        | none =>
          none
      | none =>
        none
  | none =>
    some []

end Relr.RustEmit.Mir
