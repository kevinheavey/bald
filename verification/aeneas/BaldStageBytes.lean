import BaldStage
import Straight
import LinkReferencePartSites

/-! The bytes of a section in the file, for Bald and for the reference. -/
namespace BaldStage
set_option linter.unusedSimpArgs false
open bald_output_apply_types LinkObjects LinkPlan LinkReference LinkResolve
open Relr.Elf Relr.Elf.Objects
variable {σ : Type} [Foreign σ]

/-- Bald's bytes of a section are those from its offset on. Its parser checks that they are in the file. -/
theorem stored_exact {data got : Aeneas.Std.Slice Aeneas.Std.U8} {h : bald_elf_abi.Shdr}
    (plain : h.sh_type.val ≠ 8 ∧ h.sh_type.val ≠ 0) (inside : h.sh_offset.val + h.sh_size.val ≤ data.val.length)
    (ran : bald_input_types.stored data h = .ok got) :
    got.val = (data.val.drop h.sh_offset.val).take h.sh_size.val ∧ got.val.length = h.sh_size.val := by
  have most := data.property
  have fits {x : Aeneas.Std.U64} (le : x.val ≤ data.val.length) : (Aeneas.Std.UScalar.cast .Usize x : Aeneas.Std.Usize).val = x.val := by
    rw [Aeneas.Std.UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have : Aeneas.Std.Usize.max < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      rw [Aeneas.Std.Usize.max_def]
      have same : Aeneas.Std.Usize.numBits = Aeneas.Std.UScalarTy.Usize.numBits := by simp [Aeneas.Std.Usize.numBits]
      rw [same]
      exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
    omega
  have offset := fits (x := h.sh_offset) (by omega)
  have size := fits (x := h.sh_size) (by omega)
  unfold bald_input_types.stored at ran
  obtain ⟨stop,run,wraps,sum⟩ := Straight.plusSize (Aeneas.Std.UScalar.cast .Usize h.sh_offset) (Aeneas.Std.UScalar.cast .Usize h.sh_size)
    (by rw [offset,size]; omega)
  rw [offset,size] at sum
  simp only [Aeneas.Std.bind_ok,Aeneas.Std.lift,run,wraps,Bool.false_eq_true,ite_false,Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.index] at ran
  split at ran
  · rename_i eq; exact absurd (by rw [eq]; rfl) plain.1
  · rename_i eq; exact absurd (by rw [eq]; rfl) plain.2
  split at ran
  swap
  · simp at ran
  have ran := (show _ = got by simpa using ran)
  have eq : got.val = (data.val.drop h.sh_offset.val).take h.sh_size.val := by
    have offset : h.sh_offset.val % 2 ^ System.Platform.numBits = h.sh_offset.val := by simpa using offset
    rw [← ran]
    simp only [Aeneas.Std.Slice.from_val,List.slice,offset,sum,Nat.add_sub_cancel_left]
  exact ⟨eq,by rw [eq,List.length_take,List.length_drop]; omega⟩

theorem byte_at (data : Aeneas.Std.Slice Aeneas.Std.U8) (k : Nat) (lt : k < data.val.length) :
    bytes (bytesOf data) k = (data.val[k]).val := by
  have inside : k < (bytesOf data).size := by simpa [bytesOf,ByteArray.size] using lt
  have small := (data.val[k]).hBounds
  unfold Relr.Elf.bytes
  rw [dite_eq_left inside]
  simp only [bytesOf,ByteArray.get,List.getElem_toArray,List.getElem_map]
  exact Nat.mod_eq_of_lt (by simpa using small)

/-- What the scan of a merged section reads is what the reference's part holds. -/
theorem part_bytes {idx : Nat} {p : Part} {data got : Aeneas.Std.Slice Aeneas.Std.U8} {h : bald_elf_abi.Shdr} {f : FileInfo}
    (from_ : Sourced idx (bytesOf data) p) (read : readInfoAs 8 1 (bytesOf data) = .ok f)
    (same : ∀ s ∈ f.sections.toList, p.block.id = s.index + LinkIndex.stride * idx → SameSection h s)
    (inside : h.sh_offset.val + h.sh_size.val ≤ data.val.length) (plain : Sharing.eligible p = true) (ran : bald_input_types.stored data h = .ok got) :
    p.block.sites.map Site.addend = (got.val.map fun b => (b.val : Int)) ∧ got.val.length = p.size ∧
      h.sh_flags.val = p.flags ∧ h.sh_entsize.val = p.stride := by
  obtain ⟨g,s,read',here,id,flags,stride,size,zero,kind,holds⟩ := from_
  rw [read] at read'
  cases read'
  have same := same s here id
  unfold Sharing.eligible at plain
  simp only [Bool.and_eq_true] at plain
  have full : p.zeroFill = false := by simpa using plain.1.1.1.1.1.1.1.2
  have literal_ : ∀ a ∈ p.block.sites, a.kind = .literal := fun a ma => by
    have := List.all_eq_true.mp plain.1.1.2 a ma
    simp only [Bool.and_eq_true,beq_iff_eq] at this
    exact this.1
  have loaded : s.kind ≠ 8 := by rw [full] at zero; simpa using zero.symm
  obtain ⟨range,length⟩ := stored_exact (by rw [same.kind]; exact ⟨loaded,kind⟩) inside ran
  refine ⟨?_,by rw [length,same.size,size],same.flags.trans flags.symm,same.stride.trans stride.symm⟩
  rw [holds full literal_]
  rw [same.start,same.size] at inside range
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range]
    rw [length,same.size]
  · intro i a b
    have lt : i < s.size := by simpa using a
    simp only [List.getElem_map,List.getElem_range,literal,range,List.getElem_take,List.getElem_drop]
    rw [byte_at data (s.start + i) (by omega)]

#print axioms stored_exact
#print axioms part_bytes
end BaldStage
