-- Standalone contract for the Lean 4.12 history proofs. See scripts/check-relr-aeneas.sh.
import RelrDirectory
import RelrRustDecodeTablesMir

namespace Relr.RustImage

open Store Mapping Directory

-- A slice is represented by its length and byte function. Three checks
-- precede the standard half-open range read on this 64-bit target.
def spanMir (size : Nat) (f : File) (o n : Nat) : Option (List Nat) :=
  if o < 2^64 then
    if n < 2^64 then
      if o + n < 2^64 then
        if o + n ≤ size then some (Store.read f o n) else none
      else none
    else none
  else none

def readAt (n bytes size : Nat) (f : File) (o : Nat) : Option Nat :=
  if o + n < 2^64 then
    if o + n ≤ size then
      let bs := Store.read f o n
      if bs.length = bytes then some (value bs) else none
    else none
  else none

def u16Mir := readAt 2 2
def u32Mir := readAt 4 4
def u64Mir := readAt 8 8

-- Segment::read projects away the two unused values only after checking
-- their reads. The caller supplies a position with room for a full header.
def segmentMir (size : Nat) (f : File) (o : Nat) : Option Segment := do
  let kind ← u32Mir size f o
  let _ ← u32Mir size f (o + 4)
  let offset ← u64Mir size f (o + 8)
  let vaddr ← u64Mir size f (o + 16)
  let filesz ← u64Mir size f (o + 32)
  let memsz ← u64Mir size f (o + 40)
  let _ ← u64Mir size f (o + 48)
  return ⟨kind, offset, vaddr, filesz, memsz⟩

def matchesMir (p : Nat) (s : Segment) : Bool :=
  s.kind == 1 && decide (s.vaddr ≤ p) && decide (p < min (s.vaddr + s.filesz) (2^64-1))

-- As in the decoder, outer none denotes an assertion failure.
def offsetMir (ss : List Segment) (p : Nat) : Option (Option Nat) :=
  match ss.find? (matchesMir p) with
  | none => some none
  | some s =>
    if s.vaddr ≤ p then
      let n := s.offset + (p - s.vaddr)
      if n < 2^64 then some (some n) else none
    else none

def isDynamic (s : Segment) := s.kind == 2

structure Row where
  pos : Nat
  tag : Nat
  payload : Nat

def getMir (rows : List Row) (k : Nat) : Option (Nat × Nat) :=
  (rows.find? (fun row => row.tag == k)).map fun row => (row.pos, row.payload)

def scanMir (size : Nat) (f : File) (stop : Nat) :
    Nat → Nat → List Row → Option (Option (List Row))
  | 0, _, _ => none
  | n+1, o, acc =>
    if o + 16 < 2^64 ∧ stop < 2^64 then
      if o + 16 ≤ stop then
        if o < 2^64 then
          match u64Mir size f o with
          | none => some none
          | some tag =>
            if o + 8 < 2^64 then
              match u64Mir size f (o + 8) with
              | none => some none
              | some payload =>
                let row := Row.mk o tag payload
                if row.tag = 0 then some (some acc)
                else scanMir size f stop n (o + 16) (acc ++ [row])
            else none
        else some none
      else some (some acc)
    else none

def imageMir (z : Region) (d : MappedHistory.Map) (f : File) :
    Option (Option RustTables.Image) :=
  (scanMir d.size f (z.start + z.length) (z.length / 16 + 1) z.start []).map fun result =>
    result.map fun rows =>
      ⟨some (getMir rows), fun p => (offsetMir d.segments p).join, spanMir d.size f⟩

end Relr.RustImage
