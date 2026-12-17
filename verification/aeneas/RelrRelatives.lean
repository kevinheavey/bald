import RelrImage
import RelrCollect

/-! The replacement reader takes the signed little-endian addend from
the image for each decoded address. Missing words skip just that record. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open Reader RustDecode decode

def addend (elf : Elf) (place : Std.U64) : Option Std.I64 :=
  (payload elf place 8#u64).map fun s => ⟨BitVec.ofNat 64 (value (bytes s))⟩

def recordAt (elf : Elf) (kind : Std.U32) (place : Std.U64) : Option Rela :=
  (addend elf place).map fun a => ⟨place, 0#u32, kind, a⟩

private theorem signedWord (a : Chunk) :
    core.num.I64.from_le_bytes a = (⟨BitVec.ofNat 64 (value (a.val.map UScalar.val))⟩ : Std.I64) := by
  rw [← wordValue a]
  change (⟨(word a).bv⟩ : Std.I64) = ⟨BitVec.ofNat 64 (word a).bv.toNat⟩
  rw [BitVec.ofNat_toNat]; rfl

private theorem readAddend (img : Image) (fits : FileOffsets img.parsed.elf) (place : Std.U64) :
    relatives.closure_1.Insts.CoreOpsFunctionFnTupleU64OptionI64.call img place
      ⦃ r => r = addend img.parsed.elf place ⦄ := by
  unfold relatives.closure_1.Insts.CoreOpsFunctionFnTupleU64OptionI64.call addend payload
  simp only [Image.Insts.CoreOpsDerefDerefParsedImage.deref, bind_ok]
  apply WP.spec_bind (offsetOf img.parsed.elf place fits)
  intro pos hp
  rw [← hp]
  cases pos with
  | none =>
    simp [core.option.Option.and_then, core.option.Try.branch, core.option.FromResidual.from_residual]
  | some off =>
    simp only [core.option.Option.and_then,
      relatives.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionShared4SliceU8.call_once,
      Image.Insts.CoreOpsDerefDerefParsedImage.deref, bind_ok]
    apply WP.spec_bind (spanSpec img.parsed.elf.data off 8#u64)
    rintro _ rfl
    simp only [Option.map_some, Option.bind_some]
    unfold Reader.window
    split
    · rename_i fitsWord
      have len : 8 ≤ img.parsed.elf.data.val.length - off.val := by
        simp at fitsWord
        omega
      simp [core.option.Try.branch, core.array.TryFromArrayCopySlice.try_from, len,
        core.result.Result.ok, lift, signedWord, bytes]
    · simp [core.option.Try.branch, core.option.FromResidual.from_residual]

private abbrev callback :=
  relatives.closure_2.Insts.CoreOpsFunctionFnMutTupleU64OptionRela

private theorem readRecord (img : Image) (fits : FileOffsets img.parsed.elf) (kind : Std.U32)
    (place : Std.U64) :
    callback.call_mut (kind, img) place ⦃ r => r = (recordAt img.parsed.elf kind place, (kind, img)) ⦄ := by
  simp only [relatives.closure_2.Insts.CoreOpsFunctionFnMutTupleU64OptionRela.call_mut]
  apply WP.spec_bind (readAddend img fits place)
  rintro _ rfl
  unfold recordAt
  cases addend img.parsed.elf place <;>
    simp [core.option.Try.branch, core.option.FromResidual.from_residual] <;> rfl

def records (elf : Elf) (kind : Std.U32) : TableResult → List Rela
  | .found _ places => places.filterMap fun n => recordAt elf kind ⟨BitVec.ofNat 64 n⟩
  | _ => []

theorem relativeRecords (img : Image) (kind : Std.U32) (fits : FileOffsets img.parsed.elf)
    (room : TableRoom img) :
    relatives img kind ⦃ v => v.val = records img.parsed.elf kind (expectedTable img) ⦄ := by
  unfold relatives
  apply WP.spec_bind (tableLookup img fits room)
  intro r eq
  rw [← eq]
  let places := match r with
    | .Ok (some t) => t.places
    | _ => alloc.vec.Vec.new Std.U64
  have same : records img.parsed.elf kind (describe r) = places.val.filterMap (recordAt img.parsed.elf kind) := by
    rcases r with (_ | ⟨t⟩) | msg
    · simp [places, describe, records]
    · simp [places, describe, records, values, List.filterMap_map]
    · simp [places, describe, records]
  rw [same]
  have run := collectFilterMap callback (kind, img) (recordAt img.parsed.elf kind)
    (readRecord img fits kind) places
  rcases r with (_ | ⟨t⟩) | msg <;>
    simp [core.result.Result.ok, core.option.OptionOption.flatten, core.option.Option.map,
      relatives.closure.Insts.CoreOpsFunctionFnOnceTupleTableVecU64.call_once,
      core.option.Option.unwrap_or_default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      alloc.vec.IntoIteratorVec.into_iter, alloc.vec.into_iter.IntoIter, core.iter.traits.iterator.Iterator.filter_map.default] <;>
    exact run

#print axioms relativeRecords
#print axioms decode.table
#print axioms decode.relatives
end Relr.Extracted
