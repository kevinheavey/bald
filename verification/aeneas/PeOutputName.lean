import ArgsPe
import Straight

/-! lld-link's names for the image and the files beside it: the last dot of the file file starts the extension. -/
open Aeneas Aeneas.Std Result bald_args_pe
namespace PeOutputName
set_option linter.unusedSimpArgs false

/-- `path` without the extension of its last component. -/
def stem (path : List Std.U8) : List Std.U8 :=
  let last := path.reverse.takeWhile fun b => b ≠ 46#u8 ∧ b ≠ 47#u8
  match path.reverse.drop last.length with
  | b :: front => if b = 46#u8 then front.reverse else path
  | [] => path

private theorem kept (file : List Std.U8) (dot : 46#u8 ∉ file) (slash : 47#u8 ∉ file) :
    ∀ b ∈ file.reverse, decide (b ≠ 46#u8 ∧ b ≠ 47#u8) = true := by
  intro b h
  have h := List.mem_reverse.mp h
  exact decide_eq_true ⟨fun e => by subst e; exact dot h,fun e => by subst e; exact slash h⟩

/-- A dot after the last slash starts the extension, also at the start of the file. -/
theorem stem_cut (front rest : List Std.U8) (dot : 46#u8 ∉ rest) (slash : 47#u8 ∉ rest) :
    stem (front ++ 46#u8 :: rest) = front := by
  have keep : (rest.reverse ++ 46#u8 :: front.reverse).takeWhile (fun b => b ≠ 46#u8 ∧ b ≠ 47#u8) = rest.reverse := by
    rw [List.takeWhile_append_of_pos (kept _ dot slash)]
    simp
  simp only [stem,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append,keep]
  simp

/-- A file without a dot has no extension, whatever its directory is called. -/
theorem stem_whole (directory file : List Std.U8) (root : directory = [] ∨ directory.getLast? = some 47#u8)
    (dot : 46#u8 ∉ file) (slash : 47#u8 ∉ file) : stem (directory ++ file) = directory ++ file := by
  have all := kept _ dot slash
  have keep : (file.reverse ++ directory.reverse).takeWhile (fun b => b ≠ 46#u8 ∧ b ≠ 47#u8) = file.reverse := by
    rw [List.takeWhile_append_of_pos all]
    rcases root with rfl | h
    · simp
    · rw [← List.head?_reverse] at h
      cases e : directory.reverse with
      | nil => simp
      | cons b bs => simp [e] at h; simp [h]
  simp only [stem,List.reverse_append,keep,List.length_reverse]
  rcases root with rfl | h
  · simp
  · rw [← List.head?_reverse] at h
    cases e : directory.reverse with
    | nil => simp [e] at h
    | cons b bs =>
      simp [e] at h
      simp [h]

open core.slice.iter in
theorem stem_exact (path : Slice Std.U8) :
    ∃ s, coff_stem core.marker.CopyU8 core.cmp.PartialEqU8 (core.convert.FromSame Std.U8) path = ok s ∧ s.val = stem path.val := by
  let key (b : Std.U8) : Bool := decide (b = 46#u8 ∨ b = 47#u8)
  obtain ⟨r,next,run,last,_,_⟩ := IteratorSliceIter.rposition.spec
    (coff_stem.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1TBool core.marker.CopyU8 core.cmp.PartialEqU8 (core.convert.FromSame Std.U8))
    ((),()) (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT Std.U8)
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Std.U8) key ⟨path,0⟩ (by
      intro x _
      by_cases a : x = 46#u8 <;> by_cases b : x = 47#u8 <;>
        simp [a,b,key,coff_stem.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1TBool.call_mut,
          coff_stem.closure.Insts.CoreOpsFunctionFnPairTU8Bool.call,coff_stem.closure_1.Insts.CoreOpsFunctionFnTupleTBool.call,
          core.convert.FromSame,core.cmp.PartialEqU8])
  have start : core.slice.Slice.iter path = ok ⟨path,0⟩ := rfl
  unfold coff_stem
  have front (n : Std.Usize) (h : n.val ≤ path.val.length) :
      ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) path ⟨n⟩ = ok s ∧ s.val = path.val.take n.val := by
    refine ⟨Slice.from (path.val.take n.val) (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans path.property),?_,by simp⟩
    change core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ path = _
    rw [core.slice.index.SliceIndexRangeToUsizeSlice.index,ite_eq_left (by simpa [Slice.length] using h)]
    rfl
  have all : (Slice.len path).val = path.val.length := by simp
  simp only [start,bind_ok,bind_tc_ok,run]
  cases r with
  | none =>
    obtain ⟨s,cut,is⟩ := front (Slice.len path) (by omega)
    refine ⟨s,by simpa [core.option.Option.filter,lift] using cut,?_⟩
    simp only [LastMatch,List.drop_zero] at last
    have keep : path.val.reverse.takeWhile (fun b => b ≠ 46#u8 ∧ b ≠ 47#u8) = path.val.reverse := by
      simpa using List.takeWhile_append_of_pos (l₂ := []) (p := fun b : Std.U8 => b ≠ 46#u8 ∧ b ≠ 47#u8)
        (fun b h => by simpa [key] using last b (List.mem_reverse.mp h))
    rw [is,all,List.take_length,stem,keep,List.drop_length]
  | some n =>
    obtain ⟨before,x,after,shape,pos,hit,miss⟩ := last
    simp only [List.drop_zero] at shape
    have size := congrArg List.length shape
    simp only [List.length_append,List.length_cons] at size
    have at_ : Slice.index_usize path n = ok x := by
      have here : path.val[n.val]? = some x := by rw [shape,pos]; simp
      simp [Slice.index_usize,here]
    have dot : 46#u8 ∉ after := fun h => by simpa [key] using miss _ h
    have slash : 47#u8 ∉ after := fun h => by simpa [key] using miss _ h
    by_cases d : x = 46#u8
    · obtain ⟨s,cut,is⟩ := front n (by omega)
      refine ⟨s,?_,?_⟩
      · simpa [core.option.Option.filter,coff_stem.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared3UsizeBool,
          coff_stem.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared3UsizeBool.call_once,at_,d,lift,
          coff_stem.closure.Insts.CoreOpsFunctionFnPairTU8Bool.call,core.convert.FromSame,core.cmp.PartialEqU8] using cut
      · rw [is,shape,pos,List.take_left,d,stem_cut _ _ dot slash]
    · have sep : x = 47#u8 := by simpa [key,d] using hit
      obtain ⟨s,cut,is⟩ := front (Slice.len path) (by omega)
      refine ⟨s,?_,?_⟩
      · simpa [core.option.Option.filter,coff_stem.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared3UsizeBool,
          coff_stem.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared3UsizeBool.call_once,at_,sep,lift,
          coff_stem.closure.Insts.CoreOpsFunctionFnPairTU8Bool.call,core.convert.FromSame,core.cmp.PartialEqU8] using cut
      · have shape : path.val = (before ++ [x]) ++ after := by rw [shape]; simp
        rw [is,all,List.take_length,shape,stem_whole _ _ (.inr (by simp [sep])) dot slash]

/-- The new file is the stem, a dot and the extension, for paths of any bytes. -/
theorem name_exact (path extension : Slice Std.U8) (fits : path.val.length + 1 + extension.val.length ≤ Usize.max) :
    ∃ file, coff_name path extension = ok file ∧ file.val = stem path.val ++ 46#u8 :: extension.val := by
  obtain ⟨s,run,is⟩ := stem_exact path
  have short : s.val.length ≤ path.val.length := by
    rw [is,stem]
    split
    · rename_i b front h
      have := congrArg List.length h
      simp at this
      split <;> simp
      omega
    · simp
  have clone : ∀ b : Std.U8, core.clone.CloneU8.clone b = ok b := fun _ => rfl
  obtain ⟨v,copied,v_is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s fun b _ => clone b)
  have v_is : v.val = s.val := (congrArg Slice.val v_is).symm
  obtain ⟨w,pushed,w_is⟩ := Straight.result (alloc.vec.Vec.push_spec v 46#u8 (by rw [v_is]; omega))
  obtain ⟨z,ext,z_is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 w extension (fun b _ => clone b)
    (by rw [w_is,v_is]; simp; omega))
  refine ⟨z,?_,by rw [z_is,w_is,v_is,is]; simp⟩
  unfold coff_name
  simp only [run,copied,pushed,ext,bind_ok,bind_tc_ok]

#print axioms stem_cut
#print axioms stem_whole
#print axioms name_exact
end PeOutputName
