import PatchRead

/-! A later rejection discards the whole decoded patch, including any
earlier records. The successful path returns the original body and rows. -/
open Aeneas Aeneas.Std Result ControlFlow alloc.vec patch
namespace Wasm.Patch

abbrev Decoded := Option (Data × Relocs)
abbrev Image := Option (List Std.U8 × List Reloc)

def observe (r : Decoded) : Image := r.map fun (body,rs) => (body.val,rs.val)

def Valid (len : Nat) (rs : List Reloc) := ∀ r ∈ rs, Fits len r

instance (n rs) : Decidable (Valid n rs) := by unfold Valid; infer_instance

def accepted (body : List Std.U8) (rs : List Reloc) : Image :=
  if Valid body.length rs then some (body,rs) else none

theorem loopRows (body : Data) (s : Slice Record) (i : Nat) (out : Relocs)
    (rs : List Reloc) (tail : s.val.drop i = rs.map record)
    (room : out.val.length + rs.length ≤ Std.Usize.max) :
    decode_loop ⟨s,i⟩ body out ⦃ x => observe x =
      if Valid body.val.length rs then some (body.val,out.val ++ rs) else none ⦄ := by
  induction rs generalizing i out with
  | nil =>
    unfold decode_loop
    rw [loop.eq_1]
    simp [decode_loop.body,exhausted s i tail,observe,Valid]
  | cons r rs ih =>
    simp only [List.length_cons] at room
    simp only [List.map_cons] at tail
    obtain ⟨next,eq,read⟩ := step body s i out r _ tail (by omega)
    unfold decode_loop
    rw [loop.eq_1]
    have all : Valid body.val.length (r::rs) ↔
        Fits body.val.length r ∧ Valid body.val.length rs := by simp [Valid]
    by_cases fits : Fits body.val.length r
    · have rest : s.val.drop (i+1) = rs.map record := by rw [← List.drop_drop,tail]; rfl
      obtain ⟨y,run,ys⟩ := returned (ih (i+1) next rest (by simp [eq]; omega))
      unfold decode_loop at run
      simp [read,fits,run,ys,all,eq]
    · simp [read,fits,all,observe]

theorem records (s : Bytes) (body : Data) (rs : Slice Reloc) (eq : s.val = packed rs.val) :
    (do let (blocks,_) ← core.slice.Slice.as_chunks 21#usize s
        let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter blocks
        decode_loop iter body (Vec.new Reloc)) ⦃ x => observe x = accepted body.val rs.val ⦄ := by
  let blocks := Slice.from (rs.val.map record) (by simp)
  have exactRows : s.val = blocks.val.flatMap (·.val) := by
    simp [blocks,eq,packed,List.flatMap_map]
  rw [core.slice.Slice.as_chunks.exact _ _ blocks (by simp) exactRows]
  simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  have room : (Vec.new Reloc).val.length + rs.val.length ≤ Std.Usize.max := by
    simp
  simpa [accepted] using loopRows body blocks 0 (Vec.new Reloc) rs.val (by simp [blocks]) room

#print axioms loopRows
#print axioms records

end Wasm.Patch
