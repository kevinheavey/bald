import PeDefinitionTypes
import StubBytes

/-! The names that `NAME` or `LIBRARY` in a module-definition file gives the output and the import library. -/
open Aeneas Aeneas.Std Result bald_pe_definition_types
namespace ModuleNames
set_option linter.unusedSimpArgs false

/-- A separator of directories: `/`, and `\` where the host or GNU ld takes it as one. -/
def sep (backslash : Bool) (b : Std.U8) : Bool := b.val = 47 || backslash && b.val = 92

/-- The bytes after the last separator. -/
def file (backslash : Bool) (text : List Std.U8) : List Std.U8 := (text.reverse.takeWhile (!sep backslash ·)).reverse

/-- `.dll` or `.exe`, for a file name without a dot. -/
def ending (base : List Std.U8) (dll : Bool) : List Std.U8 :=
  if base.any (·.val = 46) then [] else if dll then [46#u8,100#u8,108#u8,108#u8] else [46#u8,101#u8,120#u8,101#u8]

theorem file_plain (backslash : Bool) (l : List Std.U8) (h : ∀ x ∈ l, sep backslash x = false) : file backslash l = l := by
  unfold file
  have all : ∀ m : List Std.U8, (∀ x ∈ m, (!sep backslash x) = true) → m.takeWhile (!sep backslash ·) = m := by
    intro m
    induction m with
    | nil => simp
    | cons x m ih =>
      intro h
      have rest := ih fun y hy => h y (by simp [hy])
      simp only [List.takeWhile_cons,h x (by simp),ite_true,rest]
  rw [all _ (by simpa using h),List.reverse_reverse]

theorem file_after (backslash : Bool) (l m : List Std.U8) (x : Std.U8) (hit : sep backslash x = true)
    (h : ∀ y ∈ m, sep backslash y = false) : file backslash (l ++ x :: m) = m := by
  unfold file
  rw [List.reverse_append,List.reverse_cons,List.append_assoc,List.takeWhile_append_of_pos (by simpa using h)]
  simp [hit]

private theorem test (backslash : Bool) (x : Std.U8) :
    file_name_start.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut backslash x = ok (sep backslash x,backslash) := by
  have e : ∀ n : Std.U8, (x = n) = (x.val = n.val) := fun n => propext (UScalar.eq_equiv x n)
  unfold file_name_start.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut sep
  simp only [e]
  by_cases h : x.val = 47
  · simp [h]
  · cases backslash <;> simp [h]

theorem start_exact (text : Slice Std.U8) (backslash : Bool) :
    ∃ k, file_name_start text backslash = ok k ∧ k.val ≤ text.val.length ∧ text.val.drop k.val = file backslash text.val := by
  obtain ⟨r,next,run,last,_⟩ := core.slice.iter.IteratorSliceIter.rposition.spec
    file_name_start.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool backslash
    (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT Std.U8)
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Std.U8)
    (sep backslash) ⟨text,0⟩ (fun x _ => test backslash x)
  rw [List.drop_zero] at last
  unfold file_name_start
  simp only [core.slice.Slice.iter,run,bind_ok]
  cases r with
  | none =>
    exact ⟨0#usize,rfl,Nat.zero_le _,(file_plain backslash _ last).symm⟩
  | some n =>
    obtain ⟨before,x,after,shape,pos,hit,miss⟩ := last
    have top := text.property
    have len := congrArg List.length shape
    simp only [List.length_append,List.length_cons] at len
    obtain ⟨k,add,wrap,kv⟩ := Straight.plusSize n 1#usize (by change n.val + 1 ≤ _; omega)
    have kv : k.val = n.val + 1 := kv
    refine ⟨k,?_,by omega,?_⟩
    · simp only [core.option.Option.map_or,file_name_start.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once,uncurry,add,wrap,lift]
    · rw [shape,file_after backslash before after x hit miss,kv,pos]
      simp

/-- The directory stays only in the output's own name. -/
theorem name_exact (text : Slice Std.U8) (directory backslash dll : Bool) (room : text.val.length + 4 ≤ Std.Usize.max) :
    ∃ r, module_name text directory backslash dll = ok r ∧
      r.val = (if directory then text.val else file backslash text.val) ++ ending (file backslash text.val) dll := by
  obtain ⟨k,start,le,tail⟩ := start_exact text backslash
  obtain ⟨base,cut,bv⟩ := Stub.tail text k le
  rw [tail] at bv
  obtain ⟨i,pick,whole,wv⟩ : ∃ i, (if directory then ok 0#usize else ok k : Result Std.Usize) = ok i ∧
      ∃ w, core.slice.index.SliceIndexRangeFromUsizeSlice.index {start := i} text = ok w ∧
        w.val = if directory then text.val else file backslash text.val := by
    cases directory
    · exact ⟨k,rfl,base,cut,bv⟩
    · obtain ⟨w,run,wv⟩ := Stub.tail text 0#usize (Nat.zero_le _)
      exact ⟨0#usize,rfl,w,run,by simpa using wv⟩
  obtain ⟨run,wv⟩ := wv
  obtain ⟨v,copy,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 whole (fun _ _ => rfl))
  have vv : v.val = whole.val := by rw [same]; rfl
  have dot : core.slice.Slice.contains core.cmp.PartialEqU8 base 46#u8 = ok ((file backslash text.val).any (·.val = 46)) := by
    unfold core.slice.Slice.contains
    rw [bv]
    generalize file backslash text.val = l
    induction l with
    | nil => rfl
    | cons x l ih =>
      have cmp : core.cmp.PartialEqU8.eq 46#u8 x = ok (decide (x.val = 46)) := by
        change ok (decide (46#u8 = x)) = _
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq,UScalar.eq_equiv]
        change 46 = x.val ↔ _; omega
      rw [List.anyM_cons,cmp,List.any_cons]
      cases h : decide (x.val = 46)
      · simpa using ih
      · simp [pure]
  have short : whole.val.length ≤ text.val.length := by
    rw [wv]; split
    · exact Nat.le_refl _
    · rw [← tail]; simp
  have add : ∀ s : Slice Std.U8, s.val.length = 4 → ∃ w, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w ∧ w.val = v.val ++ s.val :=
    fun s hs => Straight.result (alloc.vec.Vec.extend_from_slice_spec _ _ _ (fun _ _ => rfl) (by rw [vv,hs]; omega))
  unfold module_name
  simp only [start,pick,core.slice.index.Slice.index,run,copy,cut,dot,bind_ok]
  unfold ending
  cases (file backslash text.val).any (·.val = 46)
  · cases dll
    · obtain ⟨w,run,are⟩ := add (Array.to_slice (Array.make 4#usize [46#u8,101#u8,120#u8,101#u8])) (by simp [Array.to_slice])
      exact ⟨w,by simp only [lift,bind_ok,Bool.false_eq_true,ite_false]; exact run,by rw [are,vv,wv]; rfl⟩
    · obtain ⟨w,run,are⟩ := add (Array.to_slice (Array.make 4#usize [46#u8,100#u8,108#u8,108#u8])) (by simp [Array.to_slice])
      exact ⟨w,by simp only [lift,bind_ok,Bool.false_eq_true,ite_false]; exact run,by rw [are,vv,wv]; rfl⟩
  · exact ⟨v,rfl,by rw [vv,wv]; simp⟩

/-- lld-link's output: the name with its directory, for a host that separates directories by `/`. -/
theorem output_exact (d : ModuleDefinition) (room : ∀ n, d.name = some n → n.bytes.val.length + 4 ≤ Std.Usize.max) :
    ∃ r, ModuleDefinition.output_name d = ok r ∧
      r.map (·.bytes.val) = d.name.map fun n => n.bytes.val ++ ending (file false n.bytes.val) d.library := by
  unfold ModuleDefinition.output_name
  cases h : d.name with
  | none =>
    exact ⟨none,by simp [core.option.Option.as_ref,core.option.Try.branch,core.option.FromResidual.from_residual],rfl⟩
  | some n =>
    have seen : n.bytes.deref.val = n.bytes.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨v,run,are⟩ := name_exact n.bytes.deref true false d.library (by rw [seen]; exact room n h)
    refine ⟨some ⟨v⟩,?_,by rw [seen] at are; simpa using are⟩
    simp only [core.option.Option.as_ref,core.option.Try.branch,bind_ok,bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,
      bstr.bstring.BString.as_vec,run,core.convert.IntoFrom.into,bstr.bstring.BString.Insts.CoreConvertFromVecU8.from,bstr.bstring.BString.new]

/-- The import library's DLL: only the file name. GNU ld goes by the statement, lld-link by what it links. -/
theorem image_exact (d : ModuleDefinition) (gnu dll : Bool) (room : ∀ n, d.name = some n → n.bytes.val.length + 4 ≤ Std.Usize.max) :
    ∃ r, ModuleDefinition.image_name d gnu dll = ok r ∧
      r.map (·.bytes.val) = d.name.map fun n =>
        file gnu n.bytes.val ++ ending (file gnu n.bytes.val) (if gnu then d.library else dll) := by
  unfold ModuleDefinition.image_name
  cases h : d.name with
  | none =>
    exact ⟨none,by simp [core.option.Option.as_ref,core.option.Try.branch,core.option.FromResidual.from_residual],rfl⟩
  | some n =>
    have seen : n.bytes.deref.val = n.bytes.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨v,run,are⟩ := name_exact n.bytes.deref false gnu (if gnu then d.library else dll) (by rw [seen]; exact room n h)
    refine ⟨some ⟨v⟩,?_,by rw [seen] at are; simpa using are⟩
    simp only [core.option.Option.as_ref,core.option.Try.branch,bind_ok,bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,
      bstr.bstring.BString.as_vec,core.convert.IntoFrom.into,bstr.bstring.BString.Insts.CoreConvertFromVecU8.from,bstr.bstring.BString.new]
    cases gnu <;> simp only [Bool.false_eq_true,ite_true,ite_false,bind_ok] at run ⊢ <;> simp only [run,bind_ok]

#print axioms name_exact
#print axioms output_exact
#print axioms image_exact
end ModuleNames
