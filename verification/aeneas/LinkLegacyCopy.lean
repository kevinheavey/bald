import LinkBatchLoop

/-! Rust reverses complete words on copy, then reflects the RELA
destinations during application. Every byte of a converted array
is subsequently overwritten, regardless of the input byte pattern. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted Relr.Elf Relr.Elf.Objects
open LinkLayout LinkObjects LinkPlan LinkResolve LinkReference.Binding
namespace LinkReference.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def copied (b : ByteArray) (f : FileInfo) (sec : Section) (fit : sec.size ≤ Std.Usize.max) : Buffer :=
  if LinkLegacy.reversed b f sec then
    .from ((List.range sec.size).map fun i =>
      scalar (bytes b (sec.start + Callbacks.reflect sec.size i))) (by simpa using fit)
  else table b sec fit

variable {b : ByteArray} {f : FileInfo} {sec : Section} {idx id : Nat} {rs : List Site}
    {inputs : List ByteArray} {p : LinkObjects.Part} {fit : sec.size ≤ Std.Usize.max}

theorem copied_length : (copied b f sec fit).val.length = sec.size := by
  unfold copied
  split
  · simp
  · exact table_length

theorem copied_word (rev : LinkLegacy.reversed b f sec)
    (whole : sec.size % 8 = 0)
    (pos : Std.U64) (within : pos.val < sec.size) :
    ∃ i, LegacyOffset.legacy.Array.impl.offset ⟨scalar sec.size,8#usize⟩ pos = ok i ∧
      (copied b f sec fit).val[pos.val]?.map UScalar.val = some (bytes b (sec.start + i.val)) := by
  have bound : Std.Usize.max < 2^64 := by
    rcases Std.Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac
  have width : (scalar sec.size : Std.U64).val = sec.size := scalar64 (Nat.lt_of_le_of_lt fit bound)
  obtain ⟨i,run,off,_,_,_⟩ := Callbacks.inside (size := scalar sec.size) (off := pos)
    (by rw [width]; exact whole) (by rw [width]; exact within)
  rw [width] at off
  refine ⟨i,run,?_⟩
  have hit : (copied b f sec fit).val[pos.val]? = some (scalar (bytes b (sec.start + i.val))) := by
    simp [copied,rev,within,off]
  rw [hit,Option.map_some]
  apply congrArg some
  refine (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt ?_)
  unfold bytes
  split
  · exact UInt8.toNat_lt _
  · decide

theorem callback_coverage (src : Origin inputs p idx b f sec) (rows : Rows idx b f sec id rs)
    (rev : LinkLegacy.reversed b f sec) (i : Nat) (inside : i < sec.size) :
    rs.any (fun a => coversByte a i) := by
  have kind : sec.kind = 1 := by
    simp only [LinkLegacy.reversed,Bool.and_eq_true,beq_iff_eq] at rev
    exact rev.1.1.1
  obtain ⟨whole,_,perm,sites⟩ := Arrays.legacy_format src kind (.inr rev)
  let k := sec.size / 8 - 1 - i / 8
  have index : k ∈ List.range (sec.size / 8) := List.mem_range.mpr (by unfold k; omega)
  obtain ⟨pos,mem,off⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_map_of_mem index))
  obtain ⟨tag,sym,dest⟩ := sites pos mem
  have active : pos ∈ activeRows b sec (rowOffsets f sec) :=
    List.mem_filter.mpr ⟨mem,by simp [skipRow,tag]⟩
  obtain ⟨n,atRow⟩ := List.mem_iff_getElem?.mp active
  obtain ⟨a,atSite,record⟩ := rows.2.2 n pos atRow
  rcases record with zero | ⟨_,_,_,_,offset,code,_⟩
  · exact (sym zero.1).elim
  rw [tag] at code
  have ty : a.kind = .abs64 := by simpa [kindOf,pure,Except.pure] using code.symm
  refine List.any_eq_true.mpr ⟨a,List.mem_of_getElem? atSite,?_⟩
  simp only [coversByte,decide_eq_true_eq,offset,dest,ty,Kind.form,Form.width]
  unfold k at off
  omega

theorem callback_complete (src : Origin inputs p idx b f sec) (rows : Rows idx b f sec id rs)
    (rev : LinkLegacy.reversed b f sec) {out : ByteArray} {base : Nat} {initial dst : List Nat}
    (len : initial.length = sec.size) (done : Replays out base rs initial dst) :
    dst.map some = memory out base sec.size := by
  have size := done.1.trans len
  apply List.ext_getElem (by simp [memory,size])
  intro i hi _
  have inside : i < sec.size := by simpa [size] using hi
  have post := done.2 i (by rw [len]; exact inside)
  rw [List.getElem?_eq_getElem (by omega),callback_coverage src rows rev i inside,ite_eq_left rfl] at post
  simpa only [memory,List.getElem_map,List.getElem_range] using post

end LinkReference.Batch
