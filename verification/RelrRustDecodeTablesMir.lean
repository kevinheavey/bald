-- Standalone contract for the Lean 4.12 history proofs. See scripts/check-relr-aeneas.sh.
import RelrRustDecodeMir

namespace Relr.RustTables

abbrev Lookup := Nat → Option (Nat × Nat)

structure Image where
  dynamic : Option Lookup
  offsetOf : Nat → Option Nat
  span : Nat → Nat → Option (List Nat)

structure Rela where
  offset : Nat
  sym : Nat
  kind : Nat
  addend : Int
  deriving DecidableEq, Repr

inductive Result where
  | missing
  | malformed
  | found (slots : Nat × Nat) (sites : List Nat)
  deriving DecidableEq, Repr

def tagsMir (lookup : Lookup) : Option ((Nat × Nat) × Nat × Nat) := do
  let a ← lookup 36
  let b ← lookup 35
  return ((a.1, b.1), a.2, b.2)

def tableMir (img : Image) : Option Result :=
  match img.dynamic.bind tagsMir with
  | none => some .missing
  | some (slots, addr, size) =>
    match (img.offsetOf addr).bind (fun o => img.span o size) with
    | none => some .malformed
    | some bytes =>
      (RustDecode.decodeMir bytes).map fun result =>
        match result with
        | none => .malformed
        | some sites => .found slots sites

def signed (x : Nat) : Int :=
  if x < 2^63 then ↑x else (x : Int) - 2^64

def valueMir (img : Image) (place : Nat) : Option Int := do
  let o ← img.offsetOf place
  let data ← img.span o 8
  if data.length = 8 then return signed (value data) else none

def recordMir (img : Image) (kind place : Nat) : Option Rela := do
  let a ← valueMir img place
  return ⟨place, 0, kind, a⟩

def relativesMir (img : Image) (kind : Nat) : Option (List Rela) :=
  (tableMir img).map fun result =>
    let places := match result with
      | .found _ sites => sites
      | _ => []
    places.filterMap (recordMir img kind)

end Relr.RustTables
