-- Standalone contract for the Lean 4.12 history proofs. See scripts/check-relr-aeneas.sh.
import RelrDualWriter
import RelrRustDecodeTables

namespace Relr.RustOrder.Mir
open RustTables Store FileHistory

def key (relative : Nat) (r : Rela) := r.kind != relative
def member (relative : Nat) (r : Rela) := r.kind == relative

abbrev Sorter := (Rela → Bool) → List Rela → List Rela

-- Checked accesses replace inbounds loads. A failed assumption, exhausted
-- fuel or out-of-range load returns none. The proof eliminates all three.
def final (pred : Rela → Bool) (rows : List Rela) (base : Nat) : Option Nat := do
  let r ← rows[base]?
  let result := base + (if pred r then 1 else 0)
  if result ≤ rows.length then some result else none

def loop (pred : Rela → Bool) (rows : List Rela) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, base, size => do
    let half := size / 2
    let mid := half + base
    let r ← rows[mid]?
    let next := if pred r then mid else base
    let left := size - half
    if left > 1 then loop pred rows fuel next left else final pred rows next

def search (pred : Rela → Bool) (rows : List Rela) : Option Nat :=
  match rows.length with
  | 0 => some 0
  | 1 => final pred rows 0
  | n+2 => loop pred rows (n+2) 0 (n+2)

structure Ordered where
  records : List Rela
  split : Nat
  deriving DecidableEq, Repr

def new (sort : Sorter) (relative : Nat) (input : List Rela) : Option Ordered :=
  let rows := sort (key relative) input
  (search (member relative) rows).map fun k => ⟨rows, k⟩

def prefixOf (o : Ordered) : Option (List Rela) :=
  if o.split ≤ o.records.length then some (o.records.take o.split) else none

def info (r : Rela) := (r.sym <<< 32) ||| r.kind

def encode (r : Rela) :=
  octets 8 r.offset ++ octets 8 (info r) ++ octets 8 (r.addend % 2^64).toNat

def table (o : Ordered) := o.records.bind encode

def countKey : Nat := 0x6ffffff9

-- The caller resolves the three tag destinations and supplies the area.
-- Outer none indicates an invalid primitive. Inner none means no room.
def rebuild (sort : Sorter) (relative : Nat) (input : List Rela) (l : Layout)
    (address capacity : Nat) (idx : Option Nat) : Option (Option (List Write)) := do
  let o ← new sort relative input
  let bytes := table o
  if bytes.length > capacity then return none
  let before := [⟨l.offset address, bytes⟩, FileHistory.word 8 false l.addrTag address,
      FileHistory.word 8 false l.sizeTag bytes.length]
  match idx with
  | none => return some (putAll before)
  | some dest =>
    let run ← prefixOf o
    return some (putAll (before ++ [FileHistory.word 8 false dest run.length]))

end Relr.RustOrder.Mir
