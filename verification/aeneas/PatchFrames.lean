import PatchWrite

/-! The unwind records in a patch blob: each one keeps the place that the first output slot for it names. -/
open Aeneas Aeneas.Std Result
namespace PatchFrames
open CacheImage CacheFields CacheWrites CacheBytes CacheEncode PatchRows PatchTables PatchWrite bald_input_cache_fingerprint
set_option linter.unusedSimpArgs false

abbrev Slot := bald_input_cache_types.FdeOutputSlot
abbrev Frame := bald_input_fingerprint.FdeRec

def names (v : Std.U32) (s : Slot) : Bool := s.input_offset = v
/-- The output place of the record that begins at `v` in its input, or none (all ones) for a function that was dropped. -/
def place (slots : List Slot) (v : Std.U32) : Std.U64 := match slots.find? (names v) with | none => core.num.U64.MAX | some s => s.output_offset
def frameRow (slots : List Slot) (f : Frame) : Triple := (f.in_off,f.len,place slots f.in_off)

private theorem range_stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]
private theorem range_next (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧ core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

abbrev Appended := AppendedFdes.Insts.Bald_input_cache_fingerprintFdeRows

private theorem get_ok {T : Type} (s : Slice T) (i : Std.Usize) (h : i.val < s.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok (some s.val[i.val]) := by
  simp [core.slice.Slice.get,core.slice.index.Usize.get,h]

theorem input_ok (a : AppendedFdes) (i : Std.Usize) (h : i.val < a.fdes.val.length) : Appended.input a i = ok (some a.fdes.val[i.val].in_off) := by
  change AppendedFdes.Insts.Bald_input_cache_fingerprintFdeRows.input a i = _
  unfold AppendedFdes.Insts.Bald_input_cache_fingerprintFdeRows.input
  follow [↓known (get_ok a.fdes i h),↓known (some_try _)]

theorem write_ok (a : AppendedFdes) (b : Slice Std.U8) (i : Std.Usize) (h : i.val < a.fdes.val.length) (v : Std.U64) (room : a.at.val + 16 ≤ b.val.length) :
    ∃ e m, Appended.write a b i v = ok (some (),⟨m,a.fdes⟩,e) ∧ m.val = a.at.val + 16 ∧ At e.val a.at.val (triple (a.fdes.val[i.val].in_off,a.fdes.val[i.val].len,v)) ∧
      Only (fun n => a.at.val ≤ n ∧ n < a.at.val + 16) b.val e.val := by
  obtain ⟨r,packed,rv⟩ := pair_ok a.fdes.val[i.val].in_off a.fdes.val[i.val].len
  have s1 : (Std.Array.to_slice r).val = both a.fdes.val[i.val].in_off a.fdes.val[i.val].len := (as_slice r).trans rv
  have s2 : (Std.Array.to_slice (core.num.U64.to_le_bytes v)).val = le64 v := as_slice _
  obtain ⟨e1,m1,run1,mv1,here1,new1⟩ := append_ok b a.at (Std.Array.to_slice r) (by rw [s1,both_length]; omega)
  rw [s1] at mv1 here1 new1
  rw [both_length] at mv1 new1
  obtain ⟨e2,m2,run2,mv2,here2,new2⟩ := append_ok e1 m1 (Std.Array.to_slice (core.num.U64.to_le_bytes v)) (by rw [s2,le64_length,new1.1]; omega)
  rw [s2] at mv2 here2 new2
  rw [le64_length] at mv2 new2
  refine ⟨e2,m2,?_,by omega,?_,(new1.more fun n => by omega).trans (new2.more fun n => by omega)⟩
  · change AppendedFdes.Insts.Bald_input_cache_fingerprintFdeRows.write a b i v = _
    unfold AppendedFdes.Insts.Bald_input_cache_fingerprintFdeRows.write
    follow [↓known (get_ok a.fdes i h),↓known (some_try _),↓known packed,↓known run1,↓known run2]
  · rw [triple,at_append]
    refine ⟨new2.at here1 fun n lo hi => by rw [both_length] at hi; omega,?_⟩
    rw [both_length,← mv1]; exact here2

/-! ### The search from the front -/

theorem find_ok (slots : Slice Slot) (v : Std.U32) :
    ∃ j, core.slice.iter.IteratorSliceIter.find (write_fdes.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5Shared3FdeOutputSlotBool Appended) ⟨slots,0⟩ v = ok (slots.val.find? (names v),j) := by
  have items : (core.iter.traits.iterator.IteratorSliceIter Slot).Yields ⟨slots,0⟩ slots.val := by simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice slots 0
  obtain ⟨j,run,_⟩ := items.find (write_fdes.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5Shared3FdeOutputSlotBool Appended) v (names v) (fun x _ => rfl)
  exact ⟨j,run⟩

private theorem place_ok (slots : List Slot) (v : Std.U32) :
    core.option.Option.map_or (write_fdes.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared3FdeOutputSlotU64 Appended) (slots.find? (names v)) core.num.U64.MAX () = ok (place slots v) := by
  unfold place core.option.Option.map_or
  cases slots.find? (names v) <;> rfl

/-- What a loop over the records leaves. -/
def Framed (slots : List Slot) (a : AppendedFdes) (i : Nat) (b e : Bytes) : Prop :=
  At e a.at.val (triples ((a.fdes.val.drop i).map (frameRow slots))) ∧ Only (fun n => a.at.val ≤ n ∧ n < a.at.val + 16 * (a.fdes.val.length - i)) b e

private theorem framed_step {slots : List Slot} {fdes : Slice Frame} {k m : Std.Usize} {i : Nat} {b e r : Bytes} (lt : i < fdes.val.length) (mv : m.val = k.val + 16)
    (here : At e k.val (triple (frameRow slots fdes.val[i]))) (new : Only (fun n => k.val ≤ n ∧ n < k.val + 16) b e) (rest : Framed slots ⟨m,fdes⟩ (i + 1) e r) :
    Framed slots ⟨k,fdes⟩ i b r := by
  have there : At r m.val (triples ((fdes.val.drop (i + 1)).map (frameRow slots))) := rest.1
  have after : Only (fun n => m.val ≤ n ∧ n < m.val + 16 * (fdes.val.length - (i + 1))) e r := rest.2
  change At r k.val _ ∧ Only (fun n => k.val ≤ n ∧ n < k.val + 16 * (fdes.val.length - i)) b r
  constructor
  · rw [List.drop_eq_getElem_cons lt,List.map_cons,triples,List.flatMap_cons,at_append]
    refine ⟨after.at here fun n lo hi both => by rw [triple_length] at hi; omega,?_⟩
    rw [triple_length,← mv]; exact there
  · exact (new.more fun n h => by omega).trans (after.more fun n h => by omega)

private theorem framed_end {slots : List Slot} {a : AppendedFdes} {i : Nat} {b : Bytes} (end_ : a.fdes.val.length ≤ i) (room : a.at.val ≤ b.length) : Framed slots a i b b := by
  refine ⟨?_,Only.refl _ _⟩
  rw [List.drop_eq_nil_iff.mpr end_]
  exact ⟨by simp [triples,part,Stub.field],by simpa [triples] using room⟩

theorem searched (slots : Slice Slot) (fdes : Slice Frame) (n : Std.Usize) (nv : n.val = fdes.val.length) : ∀ (left : Nat) (i : Std.Usize) (k : Std.Usize) (b : Slice Std.U8),
    n.val - i.val = left → k.val + 16 * left ≤ b.val.length →
      ∃ e r, write_fdes_loop0 Appended ⟨i,n⟩ ⟨k,fdes⟩ b slots = ok (some (),r,e) ∧ Framed slots.val ⟨k,fdes⟩ i.val b.val e.val := by
  intro left
  induction left with
  | zero =>
    intro i k b len room
    refine ⟨b,⟨k,fdes⟩,?_,framed_end (by simp only; omega) (by simp only; omega)⟩
    rw [write_fdes_loop0,loop.eq_1]
    unfold write_fdes_loop0.body
    follow [↓known (range_stop i n (by omega))]
  | succ left ih =>
    intro i k b len room
    have lt : i.val < fdes.val.length := by omega
    obtain ⟨j,jv,step⟩ := range_next i n (by omega)
    obtain ⟨g,find⟩ := find_ok slots fdes.val[i.val].in_off
    obtain ⟨e,m,write,mv,here,new⟩ := write_ok ⟨k,fdes⟩ b i lt (place slots.val fdes.val[i.val].in_off) (by simp only; omega)
    obtain ⟨r,a,rest,framed⟩ := ih j m e (by omega) (by rw [new.1]; simp only at mv; omega)
    refine ⟨r,a,(round ?_).trans rest,framed_step lt mv here new (by rw [← jv]; exact framed)⟩
    dsimp only
    unfold write_fdes_loop0.body
    have iter : core.slice.Slice.iter slots = ok ⟨slots,0⟩ := rfl
    follow [↓known step,↓known (input_ok ⟨k,fdes⟩ i lt),↓known (some_try _),↓known iter,↓known find,↓known (place_ok _ _),↓known write]

theorem searched1 (slots : Slice Slot) (fdes : Slice Frame) (i n : Std.Usize) (k : Std.Usize) (b : Slice Std.U8) :
    write_fdes_loop1 Appended ⟨i,n⟩ ⟨k,fdes⟩ b slots = write_fdes_loop0 Appended ⟨i,n⟩ ⟨k,fdes⟩ b slots := rfl
theorem searched3 (slots : Slice Slot) (fdes : Slice Frame) (i n : Std.Usize) (k : Std.Usize) (b : Slice Std.U8) :
    write_fdes_loop3 Appended ⟨i,n⟩ ⟨k,fdes⟩ b slots = write_fdes_loop0 Appended ⟨i,n⟩ ⟨k,fdes⟩ b slots := rfl

/-! ### The search that goes along with sorted slots -/

private theorem below (slots : Slice Slot) (v : Std.U32) :
    ∃ r, write_fdes_loop2_loop0 Appended slots v = ok r ∧ r.val = slots.val.dropWhile fun s => s.input_offset.val < v.val := by
  generalize h : slots.val = l
  induction l generalizing slots with
  | nil =>
    refine ⟨slots,?_,by rw [h]; rfl⟩
    rw [write_fdes_loop2_loop0,loop.eq_1]
    unfold write_fdes_loop2_loop0.body
    have first : core.slice.Slice.first slots = ok none := by simp [core.slice.Slice.first,h]
    follow [↓known first,core.option.Option.is_some_and,↓reduceIte,Bool.false_eq_true]
  | cons x l ih =>
    have first : core.slice.Slice.first slots = ok (some x) := by simp [core.slice.Slice.first,h]
    have test : core.option.Option.is_some_and (write_fdes.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared3FdeOutputSlotBool Appended) (some x) v = ok (decide (x.input_offset.val < v.val)) := rfl
    by_cases less : x.input_offset.val < v.val
    · have cut : core.slice.index.SliceIndexRangeFromUsizeSlice.index {start := 1#usize} slots = ok (slots.drop 1#usize) := by
        have le : (1#usize : Std.Usize).val ≤ slots.val.length := by rw [h]; simp
        simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index,Slice.length,le,ite_true]
      obtain ⟨r,run,rv⟩ := ih (slots.drop 1#usize) (by simp [Slice.drop,h])
      refine ⟨r,(round ?_).trans run,by rw [rv]; simp [less]⟩
      unfold write_fdes_loop2_loop0.body
      follow [↓known first,↓known test,less,decide_true,↓reduceIte,core.slice.index.Slice.index,↓known cut]
    · refine ⟨slots,?_,by rw [h]; simp [less]⟩
      rw [write_fdes_loop2_loop0,loop.eq_1]
      unfold write_fdes_loop2_loop0.body
      follow [↓known first,↓known test,less,decide_false,↓reduceIte,Bool.false_eq_true]

/-- In sorted slots, the first one that is not below `v` tells whether `v` has a slot. -/
theorem greedy {slots pre rest : List Slot} {v : Std.U32} (sorted : slots.Pairwise fun a b => a.input_offset.val ≤ b.input_offset.val) (split : slots = pre ++ rest)
    (low : ∀ s ∈ pre, s.input_offset.val < v.val) :
    (rest.dropWhile fun s => s.input_offset.val < v.val).head?.filter (names v) = slots.find? (names v) ∧
      ∃ pre', slots = pre' ++ (rest.dropWhile fun s => s.input_offset.val < v.val) ∧ ∀ s ∈ pre', s.input_offset.val < v.val := by
  subst split
  have no : ∀ s : Slot, s.input_offset.val < v.val → names v s = false := fun s h => by
    simp only [names,decide_eq_false_iff_not]; rintro rfl; omega
  rw [List.find?_append,List.find?_eq_none.mpr fun s mem => by simp [no s (low s mem)],Option.none_or]
  have after := (List.pairwise_append.mp sorted).2.1
  clear sorted
  induction rest generalizing pre with
  | nil => exact ⟨rfl,pre,rfl,low⟩
  | cons x l ih =>
    by_cases less : x.input_offset.val < v.val
    · have := ih (pre := pre ++ [x]) (fun s mem => by rcases List.mem_append.mp mem with m | m; exact low s m; rw [List.mem_singleton.mp m]; exact less) (List.pairwise_cons.mp after).2
      simp only [List.dropWhile_cons,less,decide_true,↓reduceIte,List.find?_cons,no x less]
      simpa using this
    · simp only [List.dropWhile_cons,less,decide_false,Bool.false_eq_true,↓reduceIte,List.head?_cons]
      refine ⟨?_,pre,rfl,low⟩
      by_cases same : names v x = true
      · simp [same]
      · have same : names v x = false := by simpa using same
        have above : ∀ s ∈ l, names v s = false := fun s mem => by
          have := (List.pairwise_cons.mp after).1 s mem
          simp only [names,decide_eq_false_iff_not] at same ⊢
          rintro rfl
          exact same (UScalar.eq_of_val_eq (by omega))
        have none_ : l.find? (names v) = none := List.find?_eq_none.mpr fun s mem => by simp [above s mem]
        rw [List.find?_cons,same,none_]; simp [same]

theorem sorted_search (slots : Slice Slot) (sorted : slots.val.Pairwise fun a b => a.input_offset.val ≤ b.input_offset.val) (fdes : Slice Frame) (n : Std.Usize)
    (nv : n.val = fdes.val.length) : ∀ (left : Nat) (i k : Std.Usize) (b : Slice Std.U8) (rest : Slice Slot) (last : Std.U32) (pre : List Slot), slots.val = pre ++ rest.val →
      (∀ s ∈ pre, s.input_offset.val < last.val) → n.val - i.val = left → k.val + 16 * left ≤ b.val.length →
        ∃ e r, write_fdes_loop2 Appended ⟨i,n⟩ ⟨k,fdes⟩ b slots rest last = ok (some (),r,e) ∧ Framed slots.val ⟨k,fdes⟩ i.val b.val e.val := by
  intro left
  induction left with
  | zero =>
    intro i k b rest last pre _ _ len room
    refine ⟨b,⟨k,fdes⟩,?_,framed_end (by simp only; omega) (by simp only; omega)⟩
    rw [write_fdes_loop2,loop.eq_1]
    unfold write_fdes_loop2.body
    follow [↓known (range_stop i n (by omega))]
  | succ left ih =>
    intro i k b rest last pre split low len room
    have lt : i.val < fdes.val.length := by omega
    obtain ⟨j,jv,step⟩ := range_next i n (by omega)
    generalize hv : fdes.val[i.val].in_off = v
    obtain ⟨from_,pre1,start,split1,low1⟩ : ∃ (from_ : Slice Slot) (pre1 : List Slot), (if v < last then ok slots else ok rest : Result (Slice Slot)) = ok from_ ∧
        slots.val = pre1 ++ from_.val ∧ ∀ s ∈ pre1, s.input_offset.val < v.val := by
      by_cases back : v < last
      · exact ⟨slots,[],by simp [back],rfl,by simp⟩
      · exact ⟨rest,pre,by simp [back],split,fun s mem => by have := low s mem; have : ¬ v.val < last.val := back; omega⟩
    obtain ⟨skipped,skip,sv⟩ := below from_ v
    obtain ⟨answer,pre2,split2,low2⟩ := greedy sorted split1 low1
    rw [← sv] at answer split2
    have first : core.slice.Slice.first skipped = ok skipped.val.head? := rfl
    have filter : core.option.Option.filter (write_fdes.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared5Shared3FdeOutputSlotBool Appended) skipped.val.head? v = ok (slots.val.find? (names v)) := by
      rw [← answer]
      cases skipped.val.head? with
      | none => rfl
      | some s =>
        unfold core.option.Option.filter
        simp only [write_fdes.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared5Shared3FdeOutputSlotBool,write_fdes.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared5Shared3FdeOutputSlotBool.call_once]
        by_cases same : s.input_offset = v <;> simp [names,same,Option.filter]
    have placed : core.option.Option.map_or (write_fdes.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared3FdeOutputSlotU64 Appended) (slots.val.find? (names v)) core.num.U64.MAX () =
        ok (place slots.val v) := place_ok _ _
    obtain ⟨e,m,write,mv,here,new⟩ := write_ok ⟨k,fdes⟩ b i lt (place slots.val v) (by simp only; omega)
    simp only at here
    obtain ⟨r,a,run,framed⟩ := ih j m e skipped v pre2 split2 low2 (by omega) (by rw [new.1]; simp only at mv; omega)
    refine ⟨r,a,(round ?_).trans run,framed_step lt mv (by rw [← hv] at here; exact here) new (by rw [← jv]; exact framed)⟩
    dsimp only
    unfold write_fdes_loop2.body
    have input := input_ok ⟨k,fdes⟩ i lt
    simp only [hv] at input
    follow [↓known step,↓known input,↓known (some_try _),↓known start,↓known skip,↓known first,↓known filter,↓known placed,↓known write]

/-- **Each unwind record keeps the first output place that is given for it.** -/
theorem frames_written (buf : Slice Std.U8) (k : Std.Usize) (fdes : Slice Frame) (n : Std.Usize) (nv : n.val = fdes.val.length) (slots : Slice Slot)
    (room : k.val + (triples (fdes.val.map (frameRow slots.val))).length ≤ buf.val.length) :
    ∃ e r, write_fdes Appended ⟨k,fdes⟩ buf n slots = ok (some (),r,e) ∧ At e.val k.val (triples (fdes.val.map (frameRow slots.val))) ∧
      Only (fun i => k.val ≤ i ∧ i < k.val + (triples (fdes.val.map (frameRow slots.val))).length) buf.val e.val := by
  rw [triples_length,List.length_map] at room ⊢
  have done : ∀ {e}, Framed slots.val ⟨k,fdes⟩ (0#usize : Std.Usize).val buf.val e → At e k.val (triples (fdes.val.map (frameRow slots.val))) ∧
      Only (fun i => k.val ≤ i ∧ i < k.val + fdes.val.length * 16) buf.val e := fun x => ⟨by simpa using x.1,x.2.more fun i h => by simp only [UScalar.ofNatCore_val_eq] at h; omega⟩
  obtain ⟨e,r,run,framed⟩ := searched slots fdes n nv n.val 0#usize k buf (by simp) (by omega)
  obtain ⟨b,test,truth⟩ := core.slice.Slice.is_sorted_by_key.pairwise (write_fdes.closure.Insts.CoreOpsFunctionFnMutTupleShared3FdeOutputSlotU32 Appended) core.cmp.PartialOrdU32 slots ()
    (·.input_offset) (fun x y => x.val ≤ y.val) (fun _ => rfl) (fun x y => by simp [core.cmp.impls.PartialOrdU32.le]) (fun _ _ _ => Nat.le_trans)
  unfold write_fdes
  split
  · exact ⟨e,r,run,done framed⟩
  dsimp only
  split
  · exact ⟨e,r,(searched1 ..).trans run,done framed⟩
  rw [known test]
  split
  · next yes =>
    obtain ⟨e,r,run,framed⟩ := sorted_search slots (truth.mp yes) fdes n nv n.val 0#usize k buf slots 0#u32 [] rfl (by simp) (by simp) (by omega)
    exact ⟨e,r,run,done framed⟩
  · exact ⟨e,r,(searched3 ..).trans run,done framed⟩

#print axioms frames_written
