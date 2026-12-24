import FrameIndexed
import UnwindRead

/-! The search table that Bald writes, in the words of the claim for every kind of output: the unwinder reads the rows from it, and finds each record.
`FrameIndexed.Has` says which bytes the file has. -/
open Aeneas Aeneas.Std Result
open SystemLink SystemLink.Unwind
namespace FrameTable

theorem relative_of {dest base : Nat} (h : Reaches dest base) : LinkReference.Frames.relative dest base = .ok (near dest base) := by
  obtain ⟨low,high⟩ := h
  have fits : (decide (-2147483648 ≤ (dest : Int)-base) && decide ((dest : Int)-base < 2147483648)) = true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq]; omega
  simp only [LinkReference.Frames.relative,fits,near]
  rfl

/-- The rows as numbers. -/
def rows (table : Slice (U64 × U64)) : List Unwind.Row := table.val.map fun r => (r.1.val,r.2.val)

/-- If all distances fit, the writer succeeds and the file has the table. -/
theorem tabled (par : bald_par.Par) (out : Slice U8) (hdr frames : U64) (table : Slice (U64 × U64)) (count : U32)
    (size : out.val.length = 12+8*table.val.length) (all : count.val = table.val.length) (room : hdr.val+4 < 2^64)
    (back : Reaches frames.val (hdr.val+4)) (reach : ∀ r ∈ rows table, Reaches r.1 hdr.val ∧ Reaches r.2 hdr.val) :
    ∃ r, bald_eh_frame_hdr.write false false par out hdr frames table count = ok (.Ok (),r) ∧ r.val.length = 12+8*table.val.length ∧
      ∀ b p, FrameIndexed.Has b p r.val → Tabled b p hdr.val frames.val (rows table) := by
  have nears : ∀ i, (h : i < table.val.length) → LinkReference.Frames.relative table.val[i].1.val hdr.val = .ok (near table.val[i].1.val hdr.val) ∧
      LinkReference.Frames.relative table.val[i].2.val hdr.val = .ok (near table.val[i].2.val hdr.val) := fun i h => by
    have := reach (table.val[i].1.val,table.val[i].2.val) (List.mem_map.mpr ⟨_,List.getElem_mem h,rfl⟩)
    exact ⟨relative_of this.1,relative_of this.2⟩
  obtain ⟨r,run,len,form,back_,count_,cells⟩ := FrameHeader.refers par out hdr frames table count size all room _ (relative_of back)
    (fun i => near (table.val[i]!).1.val hdr.val) (fun i => near (table.val[i]!).2.val hdr.val) (fun i h => by
      rw [getElem!_pos table.val i h]; exact nears i h)
  rw [size] at len
  refine ⟨r,run,len,fun b p has => ?_⟩
  have word : ∀ k, k+4 ≤ r.val.length → Relr.Elf.number b (p+k) 4 = LeFields.word r.val k := fun k fit => has.number 4 k fit
  have small : ∀ x : U64, x.val < 2^64 := fun x => x.bv.isLt
  refine ⟨(word 0 (by omega)).trans form,⟨(word 4 (by omega)).trans back_,back,small _⟩,(word 8 (by omega)).trans (count_.trans (by simp [rows])),
    fun i h => ?_,fun i h => ?_⟩
  all_goals
    have lt : i < table.val.length := by simpa [rows] using h
    have far := reach (table.val[i].1.val,table.val[i].2.val) (List.mem_map.mpr ⟨_,List.getElem_mem lt,rfl⟩)
    have own := cells i lt
    simp only [getElem!_pos table.val i lt] at own
    simp only [rows,List.getElem_map]
  · exact ⟨by rw [Nat.add_assoc]; exact (word _ (by omega)).trans own.1,far.1,small _⟩
  · exact ⟨by rw [Nat.add_assoc]; exact (word _ (by omega)).trans own.2,far.2,small _⟩

#print axioms tabled
end FrameTable
