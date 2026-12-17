import RelrCodec
import RelrMapping

/-! Shared contract for the ELF64 replacement reader. Both proof toolchains
compile this file. The reader receives the file length and bytes only. -/
namespace Relr.ReaderSpec
open Mapping

abbrev File := Nat → Nat

def read (f : File) (p n : Nat) := (List.range n).map fun i => f (p + i)
def field (f : File) (p n : Nat) := value (read f p n)

def segment (f : File) (p : Nat) : Segment :=
  ⟨field f p 4, field f (p+8) 8, field f (p+16) 8,
    field f (p+32) 8, field f (p+40) 8⟩

def headers (f : File) :=
  (List.range (field f 56 2)).map fun i => segment f (field f 32 8 + i * 56)

/-- The properties of a previously accepted file that must survive
publication. No assumption about tag values or successful decoding. -/
structure Safe (size : Nat) (f : File) : Prop where
  small : size + 16 < 2^64
  header : 64 ≤ size
  array : field f 32 8 + field f 56 2 * 56 ≤ size
  loads : layoutOk (headers f) size
  dynamic : ∀ d ∈ (headers f).find? (fun x => decide (x.kind = 2)),
    d.offset + d.filesz ≤ size

def slot (f : File) (key : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | p, n+1 =>
    let tag := field f p 8
    if tag = 0 then none
    else if tag = key then some (p+8)
    else slot f key (p+16) n

def entry (f : File) (ss : List Segment) (key : Nat) : Option (Nat × Nat) := do
  let d ← ss.find? fun s => decide (s.kind = 2)
  let p ← slot f key d.offset (d.filesz / 16)
  return (p-8, field f p 8)

inductive Table where
  | missing
  | malformed
  | found (slots : Nat × Nat) (places : List Nat)

def table (size : Nat) (f : File) : Table :=
  let ss := headers f
  match entry f ss 36, entry f ss 35 with
  | some (a, address), some (b, len) =>
    match offsetOf ss address with
    | none => .malformed
    | some p =>
      if p + len ≤ size then
        match readIncremental (read f p len) with
        | none => .malformed
        | some sites => .found (a,b) sites
      else .malformed
  | _, _ => .missing

end Relr.ReaderSpec
