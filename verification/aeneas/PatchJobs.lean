import PatchSections

/-! The jobs in a patch blob, with the marks that they leave in the flags of their sections. -/
open Aeneas Aeneas.Std Result
namespace PatchJobs
open CacheImage CacheFields CacheWrites CacheBytes CacheEncode PatchRows PatchTables PatchWrite PatchSections bald_input_cache_fingerprint
set_option linter.unusedSimpArgs false

abbrev Job := bald_input_cache_types.SectionCopyRecord

def jobRow (x : Job) : Triple := (x.section,UScalar.cast .U32 x.size,x.output_offset)
def orAt (l : Bytes) (i : Nat) (b : Std.U8) : Bytes := l.modify i (· ||| b)
/-- The body of the job's section in its input. -/
def bodyOf (sections : List Section) (x : Job) : Nat := ((sections[x.section.val]?.map fun s => s.body.len.val)).getD 0
/-- A dropped section and one that lost bytes in the layout are marked. -/
def mark (sections : List Section) (l : Bytes) (x : Job) : Bytes :=
  let l := if x.output_offset = core.num.U64.MAX then orAt l x.section.val 128#u8 else l
  if x.size.val < bodyOf sections x then orAt l x.section.val 64#u8 else l
def marked (sections : List Section) (l : Bytes) (jobs : List Job) : Bytes := jobs.foldl (mark sections) l

theorem orAt_length (l : Bytes) (i : Nat) (b : Std.U8) : (orAt l i b).length = l.length := by simp [orAt]
theorem mark_length (sections : List Section) (l : Bytes) (x : Job) : (mark sections l x).length = l.length := by
  unfold mark; dsimp only; split <;> split <;> simp only [orAt_length]

/-- One mark. -/
theorem or_if (yes : Bool) (b : Slice Std.U8) (base k : Std.Usize) (i : Nat) (l : Bytes) (bits : Std.U8) (kv : k.val = base.val + i) (h : At b.val base.val l) (lt : i < l.length) :
    ∃ v back e, core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) b k = ok (some v,back) ∧ (yes = true → back (some (v ||| bits)) = e) ∧ (yes = false → e = b) ∧
      At e.val base.val (if yes then orAt l i bits else l) ∧ Only (fun n => base.val ≤ n ∧ n < base.val + l.length) b.val e.val := by
  have room := h.2
  obtain ⟨v,back,cut,is,set⟩ := byte_mut b k (by omega)
  cases yes
  · exact ⟨v,back,b,cut,by simp,fun _ => rfl,by simpa using h,Only.refl _ _⟩
  · refine ⟨v,back,_,cut,fun _ => rfl,by simp,?_,?_⟩
    · rw [set]
      refine ⟨?_,by rw [put_length]; simpa [orAt_length] using room⟩
      simp only [↓reduceIte,orAt_length]
      apply List.ext_getElem?
      intro j
      simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop,orAt,List.getElem?_modify]
      rw [put_get _ _ _ (by simp only [List.length_singleton]; omega)]
      by_cases inside : j < l.length
      · have here := at_get h inside
        by_cases same : j = i
        · subst same
          rw [kv,here] at is
          have is : l[j] = v := by simpa [inside] using is
          simp [inside,kv,is]
        · have other : ¬ (k.val ≤ base.val + j ∧ base.val + j < k.val + [v ||| bits].length) := by simp only [List.length_singleton]; omega
          have ne : i ≠ j := fun e => same e.symm
          simp only [inside,↓reduceIte,other,here,ne]
          simp
      · simp [inside,List.getElem?_eq_none (Nat.le_of_not_lt inside)]
    · rw [set]
      exact (put_only _ _ _ (by simp only [List.length_singleton]; omega)).more fun n => by simp only [List.length_singleton]; omega

abbrev rowsOf (l : List Job) : Bytes := l.flatMap fun x => triple (jobRow x)

open core.iter.traits.iterator in
theorem jobs_loop_written (sections : Slice Section) (flags : Std.Usize) {i : core.slice.iter.Iter Job} {l : List Job} (items : (IteratorSliceIter Job).Yields i l) :
    ∀ (b : Slice Std.U8) (k : Std.Usize) (fs : Bytes), At b.val flags.val fs → fs.length = sections.val.length → flags.val + fs.length ≤ k.val →
      k.val + (rowsOf l).length ≤ b.val.length → (∀ x ∈ l, x.section.val < sections.val.length ∧ x.size.val ≤ Std.U32.max) →
      ∃ e, write_jobs_loop i b flags sections k = ok (.Ok (),e) ∧ At e.val flags.val (marked sections.val fs l) ∧ At e.val k.val (rowsOf l) ∧
        Only (fun n => (flags.val ≤ n ∧ n < flags.val + fs.length) ∨ (k.val ≤ n ∧ n < k.val + (rowsOf l).length)) b.val e.val := by
  induction items with
  | nil stop =>
    intro b k fs h len r1 r2 good
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    refine ⟨b,?_,h,⟨by simp [rowsOf,part,Stub.field],by simpa [rowsOf] using r2⟩,Only.refl _ _⟩
    rw [write_jobs_loop,loop.eq_1]; unfold write_jobs_loop.body; follow [↓known stop]
  | @cons i j x l step _ ih =>
    intro b k fs h len r1 r2 good
    have step : core.slice.iter.IteratorSliceIter.next i = ok (some x,j) := step
    have cap : b.val.length ≤ Std.Usize.max := b.property
    obtain ⟨inside,small⟩ := good x (List.mem_cons_self ..)
    have split_ : rowsOf (x :: l) = triple (jobRow x) ++ rowsOf l := rfl
    rw [split_,List.length_append,triple_length] at r2
    have idx : (bald_input_types.SectionId.index x.section) = ok (UScalar.cast .Usize x.section) := rfl
    have iv : (UScalar.cast .Usize x.section : Std.Usize).val = x.section.val := by simp
    generalize (UScalar.cast .Usize x.section : Std.Usize) = ix at idx iv
    obtain ⟨p,sum,pv⟩ := add_ok flags ix (by omega)
    have sum : lift (Std.Usize.checked_add flags ix) = ok (some p) := congrArg ok sum
    rw [iv] at pv
    obtain ⟨v1,back1,b1,cut1,y1,n1,f1,o1⟩ := or_if (decide (x.output_offset = core.num.U64.MAX)) b flags p x.section.val fs 128#u8 pv h (by omega)
    have l1 := o1.1
    generalize e1 : (if decide (x.output_offset = core.num.U64.MAX) = true then orAt fs x.section.val 128#u8 else fs) = fs1 at f1
    have len1 : fs1.length = fs.length := by rw [← e1]; split <;> simp only [orAt_length]
    obtain ⟨v2,back2,b2,cut2,y2,n2,f2,o2⟩ := or_if (decide (x.size.val < bodyOf sections.val x)) b1 flags p x.section.val fs1 64#u8 pv f1 (by omega)
    have l2 := o2.1
    have marks : (if decide (x.size.val < bodyOf sections.val x) = true then orAt fs1 x.section.val 64#u8 else fs1) = mark sections.val fs x := by
      rw [← e1]; unfold mark; simp only [decide_eq_true_eq]
    rw [marks] at f2
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_fingerprint.SecFp) sections ix = ok (some (sections.val[x.section.val]'inside)) := by
      have at_ : sections[ix]? = some (sections.val[x.section.val]'inside) := by
        change sections.val[ix.val]? = _; rw [iv]; exact List.getElem?_eq_getElem inside
      simp only [core.slice.Slice.get,core.slice.index.Usize.get,at_]
    have body_ : bodyOf sections.val x = (sections.val[x.section.val]'inside).body.len.val := by
      unfold bodyOf; rw [List.getElem?_eq_getElem inside]; rfl
    generalize (sections.val[x.section.val]'inside) = sec at got body_
    have cmp : x.size < UScalar.cast .U64 sec.body.len ↔ x.size.val < bodyOf sections.val x := by
      rw [body_,← cast64 sec.body.len]; exact Iff.rfl
    have thinned := thin64 small
    obtain ⟨r,packed,rv⟩ := pair_ok x.section (UScalar.cast .U32 x.size)
    have same : (Std.Array.to_slice r).val = both x.section (UScalar.cast .U32 x.size) := (as_slice r).trans rv
    obtain ⟨b3,k3,run3,m3,h3,o3⟩ := append_ok b2 k (Std.Array.to_slice r) (by rw [same,both_length]; omega)
    rw [same] at m3 h3 o3
    have l3 := o3.1
    rw [both_length] at m3 o3
    have same' : (Std.Array.to_slice (core.num.U64.to_le_bytes x.output_offset)).val = le64 x.output_offset := as_slice _
    obtain ⟨b4,k4,run4,m4,h4,o4⟩ := append_ok b3 k3 (Std.Array.to_slice (core.num.U64.to_le_bytes x.output_offset)) (by rw [same',le64_length]; omega)
    rw [same'] at m4 h4 o4
    have l4 := o4.1
    rw [le64_length] at m4 o4
    have lm := mark_length sections.val fs x
    have f4 : At b4.val flags.val (mark sections.val fs x) := o4.at (o3.at f2 (by intro n lo hi; omega)) (by intro n lo hi; omega)
    obtain ⟨e,run,t1,t2,o5⟩ := ih b4 k4 (mark sections.val fs x) f4 (by omega) (by omega) (by omega) (fun y mem => good y (List.mem_cons_of_mem _ mem))
    refine ⟨e,(round ?_).trans run,t1,?_,?_⟩
    · dsimp only
      unfold write_jobs_loop.body
      have get_ : bald_input_types.SectionId.get x.section = ok x.section := rfl
      by_cases c : x.output_offset = core.num.U64.MAX <;> by_cases d : x.size < UScalar.cast .U64 sec.body.len
      · have y1 := y1 (by simpa using c)
        have run4 := run4; rw [c] at run4
        have y2 := y2 (by simpa using cmp.mp d)
        follow [↓known step,c,d,↓known idx,↓known sum,↓known cut1,↓known (allow_some v1),↓known (pass_ok v1),↓known got,y1,↓known cut2,↓known (allow_some v2),↓known (pass_ok v2),y2,
          ↓known get_,↓known thinned,core.result.Result.map_err,↓known packed,↓known run3,↓known run4,↓known (some_try ()),↓reduceIte]
      · have y1 := y1 (by simpa using c)
        have run4 := run4; rw [c] at run4
        have n2 := n2 (by simpa using fun h => d (cmp.mpr h))
        subst n2
        follow [↓known step,c,d,↓known idx,↓known sum,↓known cut1,↓known (allow_some v1),↓known (pass_ok v1),↓known got,y1,
          ↓known get_,↓known thinned,core.result.Result.map_err,↓known packed,↓known run3,↓known run4,↓known (some_try ()),↓reduceIte]
      · have n1 := n1 (by simpa using c)
        subst n1
        have y2 := y2 (by simpa using cmp.mp d)
        follow [↓known step,c,d,↓known idx,↓known sum,↓known got,↓known cut2,↓known (allow_some v2),↓known (pass_ok v2),y2,
          ↓known get_,↓known thinned,core.result.Result.map_err,↓known packed,↓known run3,↓known run4,↓known (some_try ()),↓reduceIte]
      · have n1 := n1 (by simpa using c)
        subst n1
        have n2 := n2 (by simpa using fun h => d (cmp.mpr h))
        subst n2
        follow [↓known step,c,d,↓known idx,↓known sum,↓known got,
          ↓known get_,↓known thinned,core.result.Result.map_err,↓known packed,↓known run3,↓known run4,↓known (some_try ()),↓reduceIte]
    · rw [split_,at_append,triple_length]
      refine ⟨?_,by rw [show k.val + 16 = k4.val by omega]; exact t2⟩
      change At e.val k.val (both x.section (UScalar.cast .U32 x.size) ++ le64 x.output_offset)
      rw [at_append,both_length,← m3]
      refine ⟨o5.at (o4.at h3 ?_) ?_,o5.at h4 ?_⟩ <;> (intro n lo hi; simp only [both_length,le64_length] at hi; omega)
    · have a1 := o1.more (Q := fun n => (flags.val ≤ n ∧ n < flags.val + fs.length) ∨ (k.val ≤ n ∧ n < k.val + (rowsOf (x :: l)).length)) (fun n => by omega)
      rw [split_,List.length_append,triple_length] at a1 ⊢
      exact a1.trans ((o2.more fun n => by omega).trans ((o3.more fun n => by omega).trans ((o4.more fun n => by omega).trans (o5.more fun n => by omega))))

#print axioms jobs_loop_written
