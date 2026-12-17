import RelrReaderTags
import RelrRelatives

/-! The shared table result suffices to start the next transaction.
The file supplies the program headers, tags, table and implicit addends. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open Reader decode

def observation : TableResult → ReaderSpec.Table
  | .absent => .missing
  | .malformed _ => .malformed
  | .found tags places => .found (tags.address.val, tags.size.val) places

structure Ready (s : Slice Std.U8) : Prop where
  small : s.val.length + 16 < 2^64
  ph : HeaderRoom s
  dyn : DirectoryRoom s (programs s)
  fits : FileOffsets (imageFromBytes s).parsed.elf
  room : TableRoom (imageFromBytes s)

private theorem offsetEq (s : Slice Std.U8) (ok : Ready s) (addr : Std.U64) :
    Mapping.offsetOf (ReaderSpec.headers (file s)) addr.val =
      fileOffset (imageFromBytes s).parsed.elf addr := by
  have packed : (Reader.pack (programs s)).val = programs s := by
    obtain ⟨_, v, _, eq⟩ := WP.spec_exists (readHeaders s ok.ph)
    rw [← eq, repack]
  have fit := ok.fits
  simp only [FileOffsets, imageFromBytes, packed] at fit
  rw [← programEq s ok.ph, mapEq _ addr fit]
  simp only [imageFromBytes, fileOffset, packed]

private theorem windowEq (s : Slice Std.U8) (p n : Nat) :
    (Reader.window s p n).bind (fun input => readIncremental (bytes input)) =
      if p + n ≤ s.val.length then readIncremental (ReaderSpec.read (file s) p n) else none := by
  unfold Reader.window
  split
  · rename_i h
    simp [bytes, readBytes s p n h]
  · simp

private theorem agree (s : Slice Std.U8) (ok : Ready s) :
    observation (expectedTable (imageFromBytes s)) = ReaderSpec.table s.val.length (file s) := by
  have a := entryEq s 36#u64 ok.small ok.ph ok.dyn
  have b := entryEq s 35#u64 ok.small ok.ph ok.dyn
  simp only [show (36#u64).val = 36 by rfl] at a
  simp only [show (35#u64).val = 35 by rfl] at b
  unfold expectedTable imageTags ReaderSpec.table
  dsimp only
  rw [← a, ← b]
  change observation (match (directory s (programs s)).bind tagsFor with
    | none => .absent
    | some (tags, address, size) =>
      match (payload (imageFromBytes s).parsed.elf address size).bind
          (fun input => readIncremental (bytes input)) with
      | none => .malformed "the packed relocations are malformed"
      | some places => .found tags places) = _
  cases dir : directory s (programs s) with
  | none => rfl
  | some d =>
    simp only [Option.bind_some, tagsFor, Option.bind_eq_bind]
    cases key : entry d 36#u64 with
    | none => rfl
    | some item =>
      rcases item with ⟨aPos, addr⟩
      cases len : entry d 35#u64 with
      | none => rfl
      | some item =>
        rcases item with ⟨bPos, size⟩
        simp only [Option.bind_some, Option.map_some, pair, payload, offsetEq s ok]
        cases mapped : fileOffset (imageFromBytes s).parsed.elf addr with
        | none => rfl
        | some p =>
          simp only [Option.bind_some, imageFromBytes, windowEq]
          by_cases h : p + size.val ≤ s.val.length
          · simp only [ite_eq_left h]
            cases readIncremental (ReaderSpec.read (file s) p size.val) <;> rfl
          · simp [h, observation]

theorem restartTable (s : Slice Std.U8) (ok : Ready s) :
    reopen s ⦃ r => ∃ image, r = some image ∧
      decode.table image ⦃ t =>
        observation (describe t) = ReaderSpec.table s.val.length (file s) ⦄ ⦄ := by
  apply WP.spec_mono (coldRead s ok.small ok.ph ok.dyn)
  rintro _ rfl
  refine ⟨_, rfl, ?_⟩
  apply WP.spec_mono (tableLookup _ ok.fits ok.room)
  intro t h
  rw [h, agree s ok]

theorem restartRecords (s : Slice Std.U8) (ok : Ready s) (kind : Std.U32) :
    reopen s ⦃ r => ∃ image, r = some image ∧
      relatives image kind ⦃ v =>
        v.val = records (imageFromBytes s).parsed.elf kind (expectedTable (imageFromBytes s)) ⦄ ⦄ := by
  apply WP.spec_mono (coldRead s ok.small ok.ph ok.dyn)
  rintro _ rfl
  exact ⟨_, rfl, relativeRecords _ kind ok.fits ok.room⟩

#print axioms restartTable
#print axioms restartRecords
end Relr.Extracted
