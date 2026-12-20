import BaldElfRelr.Funs
import Layout
import RelrWriter
import Flip

/-! Observations of the generated functions on concrete counterexamples.
The runner checks these on both the clean translation and one edit at a time. -/
open Aeneas Aeneas.Std Result layout bald_elf_relr

private def emitSlot (width index : Std.Usize) (v : Slice Std.U64) : Option (List Nat) :=
  let t : relr_writer.RelrSlots := ⟨0#usize, width, v.len, 2#usize⟩
  let dst := Slice.from (List.replicate width.val 0#u8) (by simp; scalar_tac)
  let reader := relr_writer.section.closure.Insts.CoreOpsFunctionFnTupleUsizeU64
  match (t.emit (core.ops.function.FnOnceShared reader) dst index v).match with
  | .ok data => some (data.val.map UScalar.val)
  | _ => none

-- A duplicate pair encodes to one address. Inspect padding on ELF64 and
-- the low four bytes of the address on ELF32.
def X01 := emitSlot 8#usize 1#usize (Slice.from [4096#u64] (by scalar_tac))
def X02 := emitSlot 4#usize 0#usize (Slice.from [0x12345678#u64] (by scalar_tac))

inductive Outcome where
  | retry (hint : Nat)
  | ready (hint : Nat) (payload : Option (List Nat))
  deriving BEq

private def observe (bytes : Std.U64) (data : alloc.vec.Vec Std.U64) (fit : Bool)
    (width : Std.U64 := 8#u64) :
    Option Outcome :=
  match (actual 0#u64 (some ⟨bytes, data⟩) width fit).match with
  | .ok (.Retry, h) => some (.retry h.val)
  | .ok (.Ready none, h) => some (.ready h.val none)
  | .ok (.Ready (some v), h) =>
    some (.ready h.val (some ((v : alloc.vec.Vec Std.U64).val.map UScalar.val)))
  | _ => none

private def pair := alloc.vec.Vec.from [4096#u64, 3#u64] (by scalar_tac)

def X04 := observe 24#u64 pair false
def X05 := observe 8#u64 (alloc.vec.Vec.new Std.U64) true
def X68 := observe 16#u64 pair false
def X78 := observe 8#u64 pair false 4#u64

private def observeWords (r : Result (alloc.vec.Vec Std.U64 × Slice Std.U64)) : Option (List Nat) :=
  match r.match with
  | .ok (v, _) => some (v.val.map UScalar.val)
  | _ => none

-- Slot 32 belongs in a second ELF32 bitmap. An authenticated address
-- two bytes past an accepted site must become a new literal.
def ELF1 := observeWords
  (bald_elf_relr.encode (Slice.from [0#u64, 4#u64, 128#u64] (by scalar_tac)) .Four)
def ELF2 := observeWords (encode_auth (Slice.from [0#u64, 8#u64, 10#u64] (by scalar_tac)))

-- Swapping the first field must leave the suffix untouched.
def X76 : Option (List Nat) :=
  let bytes := Slice.from [1#u8, 2#u8, 3#u8, 4#u8, 5#u8] (by scalar_tac)
  match (flip.flip 4#usize bytes).match with
  | .ok out => some (out.val.map UScalar.val)
  | _ => none

-- The second bit denotes the site one ELF64 word beyond the base.
def X77 : Option Nat :=
  let it : decode.Bitmap := ⟨4096#u64, 2#u64⟩
  match (decode.Bitmap.Insts.CoreIterTraitsIteratorIteratorU64.next it).match with
  | .ok (some place, _) => some place.val
  | _ => none

def X80 : Option (List Nat) :=
  match (sites.SortedSites.sort (Slice.from [16#u64, 8#u64] (by scalar_tac))).match with
  | .ok (a, _) => some (a.val.map UScalar.val)
  | _ => none
