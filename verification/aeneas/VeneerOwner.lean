import Straight
import VeneerRanges

/-! Which allocated output section a call target lies in. Ranges come sorted
by start, as the sweep requires, and may nest or overlap in any way. -/
open Aeneas Aeneas.Std Result ControlFlow bald_veneer_ranges
namespace VeneerOwner
set_option linter.unusedSimpArgs false

/-- A half-open range and the output section it belongs to. -/
abbrev Range := Std.U64 × Std.U64 × Std.Usize

def Contains (t : Nat) (r : Range) : Prop := r.1.val ≤ t ∧ t < r.2.1.val

instance (t : Nat) (r : Range) : Decidable (Contains t r) := inferInstanceAs (Decidable (_ ∧ _))

/-- The range at `k` meets no other. -/
def Alone (l : List Range) (k : Nat) : Prop :=
  ∃ r, l[k]? = some r ∧ ∀ m s, l[m]? = some s → m ≠ k → s.2.1.val ≤ r.1.val ∨ r.2.1.val ≤ s.1.val

/-- What the sweep may assume of its ranges. -/
structure Sorted (l : List Range) (outputs : Nat) : Prop where
  starts : l.Pairwise (·.1.val ≤ ·.1.val)
  nonempty : ∀ r ∈ l, r.1.val < r.2.1.val
  known : ∀ r ∈ l, r.2.2.val < outputs
  once : (l.map (·.2.2)).Nodup

abbrev Sweep := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Range)

private theorem step (s : Slice Range) (i j : Std.Usize) (r : Range) (h : s.val[i.val]? = some r)
    (inc : j.val = i.val + 1) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Range)
      (⟨⟨s,i.val⟩,i⟩ : Sweep) = ok (some (i,r),⟨⟨s,j.val⟩,j⟩) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨k,run,_,kv⟩ := Straight.plusSize i 1#usize (by
    have := j.hBounds
    scalar_tac)
  obtain rfl : k = j := UScalar.eq_of_val_eq (kv.trans inc.symm)
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,lt,run,inc]
  rfl

private theorem stop (s : Slice Range) (i : Std.Usize) (h : s.val.length ≤ i.val) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Range)
      (⟨⟨s,i.val⟩,i⟩ : Sweep) = ok (none,⟨⟨s,i.val⟩,i⟩) := by
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,Nat.not_lt.mpr h]

/-- The flags after the first `k` ranges. -/
private def Swept (l : List Range) (k : Nat) (flags : List Bool) : Prop :=
  ∀ i, flags[i]? = some true ↔ i < flags.length ∧ ∃ m r, m < k ∧ l[m]? = some r ∧ r.2.2.val = i ∧ Alone l m

private theorem ordered {l : List Range} (h : l.Pairwise (·.1.val ≤ ·.1.val)) {a b : Nat} {r q : Range}
    (ha : l[a]? = some r) (hb : l[b]? = some q) (le : a ≤ b) : r.1.val ≤ q.1.val := by
  obtain ⟨la,rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨lb,rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.lt_or_eq_of_le le with lt|rfl
  · exact List.pairwise_iff_getElem.mp h a b la lb lt
  · exact le_rfl

private theorem following (s : Slice Range) (j : Std.Usize) : ∃ next : Std.U64,
    (∃ o, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Range) s j = ok o ∧
      core.option.Option.map_or isolated.closure.Insts.CoreOpsFunctionFnOnceTupleShared1TupleU64U64UsizeU64
        o core.num.U64.MAX () = ok next) ∧
      ∀ x : Std.U64, x.val ≤ next.val ↔ ∀ q, s.val[j.val]? = some q → x.val ≤ q.1.val := by
  cases h : s.val[j.val]? with
  | none =>
    refine ⟨core.num.U64.MAX,⟨none,by simp [core.slice.Slice.get,h],rfl⟩,fun x => ?_⟩
    simp only [reduceCtorEq,false_implies,implies_true,iff_true]
    exact Nat.le_of_lt_succ x.hBounds
  | some q =>
    exact ⟨q.1,⟨some q,by simp [core.slice.Slice.get,h],rfl⟩,fun x => by simp⟩

open Classical in
private theorem turn (s : Slice Range) (outputs : Nat) (sorted : Sorted s.val outputs) (i j : Std.Usize) (r : Range)
    (here : s.val[i.val]? = some r) (inc : j.val = i.val + 1) (flags : alloc.vec.Vec Bool)
    (size : flags.val.length = outputs) (swept : Swept s.val i.val flags.val) (reach : Std.U64)
    (reached : ∀ x, reach.val ≤ x ↔ ∀ m q, m < i.val → s.val[m]? = some q → q.2.1.val ≤ x) :
    ∃ (flags' : alloc.vec.Vec Bool) (reach' : Std.U64),
      isolated_loop.body s ⟨⟨s,i.val⟩,i⟩ flags reach = ok (cont (⟨⟨s,j.val⟩,j⟩,flags',reach')) ∧
      flags'.val.length = outputs ∧ Swept s.val j.val flags'.val ∧
      ∀ x, reach'.val ≤ x ↔ ∀ m q, m < j.val → s.val[m]? = some q → q.2.1.val ≤ x := by
  obtain ⟨start,«end»,index⟩ := r
  have mem := List.mem_of_getElem? here
  have open_ := sorted.nonempty _ mem
  have known := sorted.known _ mem
  simp only at open_ known
  obtain ⟨k,run,wrap,kv⟩ := Straight.plusSize i 1#usize (by
    have := j.hBounds
    scalar_tac)
  obtain rfl : k = j := UScalar.eq_of_val_eq (kv.trans inc.symm)
  obtain ⟨next,⟨o,look,pick⟩,bound⟩ := following s k
  have alone : (reach.val ≤ start.val ∧ «end».val ≤ next.val) ↔ Alone s.val i.val := by
    rw [reached,bound]
    constructor
    · rintro ⟨before,after⟩
      refine ⟨_,here,fun m q hm ne => ?_⟩
      rcases Nat.lt_or_gt_of_ne ne with lt|gt
      · exact .inl (before m q lt hm)
      · have : k.val < s.val.length := by
          have := (List.getElem?_eq_some_iff.mp hm).1
          omega
        have here' := List.getElem?_eq_getElem this
        exact .inr ((after _ here').trans (ordered sorted.starts here' hm (by omega)))
    · rintro ⟨r,hr,apart⟩
      obtain rfl := Option.some.inj (here.symm.trans hr)
      constructor
      · intro m q lt hm
        have := ordered sorted.starts hm here lt.le
        rcases apart m q hm lt.ne with h|h
        · exact h
        · simp only at h this
          omega
      · intro q hq
        have after := ordered sorted.starts here hq (by omega)
        have some_ := sorted.nonempty _ (List.mem_of_getElem? hq)
        rcases apart k.val q hq (by omega) with h|h
        · simp only at h after
          omega
        · exact h
  obtain ⟨⟨old,back⟩,taken,_,rfl⟩ := Straight.result
    (alloc.vec.Vec.index_mut_usize_spec flags index (by simpa [alloc.vec.Vec.length,size] using known))
  have flag : (if start ≥ reach then ok (decide (next ≥ «end»)) else ok false : Result Bool) =
      ok (decide (Alone s.val i.val)) := by
    by_cases a : reach.val ≤ start.val
    · rw [ite_eq_left (show start ≥ reach from a)]
      congr 1
      exact decide_eq_decide.mpr ⟨fun b => alone.mp ⟨a,b⟩,fun h => (alone.mpr h).2⟩
    · rw [ite_eq_right (show ¬ start ≥ reach from a)]
      congr 1
      exact (decide_eq_false fun h => a (alone.mpr h).1).symm
  refine ⟨flags.set index (decide (Alone s.val i.val)),core.cmp.impls.OrdU64.max reach «end»,?_,?_,?_,?_⟩
  · simp only [isolated_loop.body,step s i k _ here inc,bind_ok,uncurry,run,wrap,lift,look,pick,flag,
      alloc.vec.Vec.index_mut_slice_index,taken]
  · simp [size]
  · intro x
    have at_ : index.val = x → ((flags.set index (decide (Alone s.val i.val))).val[x]? = some true ↔
        Alone s.val i.val) := by
      rintro rfl
      simp [size,known]
    have off : index.val ≠ x →
        (flags.set index (decide (Alone s.val i.val))).val[x]? = flags.val[x]? := by
      intro ne
      simp [List.getElem?_set_ne ne]
    have same : (flags.set index (decide (Alone s.val i.val))).val.length = flags.val.length := by simp
    rw [same]
    by_cases e : index.val = x
    · rw [at_ e]
      constructor
      · exact fun h => ⟨by omega,i.val,_,by omega,here,e,h⟩
      · rintro ⟨_,m,q,_,hm,hq,h⟩
        have : m = i.val := by
          obtain ⟨lm,qe⟩ := List.getElem?_eq_some_iff.mp hm
          obtain ⟨li,ie⟩ := List.getElem?_eq_some_iff.mp here
          refine (List.Nodup.getElem_inj_iff sorted.once (hi := by simpa using lm) (hj := by simpa using li)).mp ?_
          apply UScalar.eq_of_val_eq
          simp only [List.getElem_map]
          rw [show s.val[m] = q from qe,show s.val[i.val] = _ from ie]
          exact hq.trans e.symm
        exact this ▸ h
    · rw [off e,swept]
      constructor
      · rintro ⟨lt,m,q,mi,rest⟩
        exact ⟨lt,m,q,by omega,rest⟩
      · rintro ⟨lt,m,q,mk,hm,hq,h⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (inc ▸ mk)) with mi|rfl
        · exact ⟨lt,m,q,mi,hm,hq,h⟩
        · obtain rfl := Option.some.inj (here.symm.trans hm)
          exact absurd hq e
  · intro x
    rw [core.cmp.impls.OrdU64.max_val,Nat.max_le,reached]
    constructor
    · rintro ⟨before,last⟩ m q lt hm
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (inc ▸ lt)) with lt|rfl
      · exact before m q lt hm
      · obtain rfl := Option.some.inj (here.symm.trans hm)
        exact last
    · exact fun all => ⟨fun m q lt hm => all m q (by omega) hm,all i.val _ (by omega) here⟩

private theorem sweep (s : Slice Range) (outputs : Nat) (sorted : Sorted s.val outputs) (n : Nat) :
    ∀ (i : Std.Usize) (flags : alloc.vec.Vec Bool) (reach : Std.U64), i.val + n = s.val.length →
      flags.val.length = outputs → Swept s.val i.val flags.val →
      (∀ x, reach.val ≤ x ↔ ∀ m q, m < i.val → s.val[m]? = some q → q.2.1.val ≤ x) →
      ∃ out, isolated_loop ⟨⟨s,i.val⟩,i⟩ s flags reach = ok out ∧ out.val.length = outputs ∧
        Swept s.val s.val.length out.val := by
  induction n with
  | zero =>
    intro i flags reach at_end size swept _
    refine ⟨flags,?_,size,by rw [← at_end]; exact swept⟩
    rw [isolated_loop,loop.eq_def]
    simp only [isolated_loop.body,stop s i (by omega),bind_ok,uncurry]
  | succ n ih =>
    intro i flags reach more size swept reached
    have lt : i.val < s.val.length := by omega
    obtain ⟨j,_,_,jv⟩ := Straight.plusSize i 1#usize (by
      have := s.property
      scalar_tac)
    obtain ⟨flags',reach',run,size',swept',reached'⟩ :=
      turn s outputs sorted i j _ (List.getElem?_eq_getElem lt) jv flags size swept reach reached
    obtain ⟨out,rest,done⟩ := ih j flags' reach' (by have : j.val = i.val + 1 := jv; omega) size' swept' reached'
    refine ⟨out,?_,done⟩
    rw [isolated_loop,loop.eq_def]
    simp only [run,bind_ok]
    exact rest

/-- The sweep flags exactly the output sections whose range meets no other,
for any number of ranges. -/
theorem isolated_alone (s : Slice Range) (len : Std.Usize) (sorted : Sorted s.val len.val) :
    ∃ flags, isolated s len = ok flags ∧ flags.val.length = len.val ∧
      ∀ i, flags.val[i]? = some true ↔ ∃ m r, s.val[m]? = some r ∧ r.2.2.val = i ∧ Alone s.val m := by
  obtain ⟨blank,make,zeros,_⟩ := Straight.result
    (alloc.vec.from_elem_global_spec core.clone.CloneBool false len (by rfl))
  obtain ⟨out,run,size,swept⟩ := sweep s len.val sorted s.val.length 0#usize blank 0#u64 (Nat.zero_add _)
    (by simp [zeros]) (fun i => by simp [zeros,List.getElem?_replicate]) (fun x => by simp)
  refine ⟨out,?_,size,fun i => ?_⟩
  · simp only [isolated,make,bind_ok,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default]
    exact run
  · rw [swept,size]
    constructor
    · rintro ⟨_,m,r,_,rest⟩
      exact ⟨m,r,rest⟩
    · rintro ⟨m,r,hm,hr,h⟩
      exact ⟨hr ▸ sorted.known r (List.mem_of_getElem? hm),m,r,(List.getElem?_eq_some_iff.mp hm).1,hm,hr,h⟩

/-! ## The number of ranges holding an address -/

private theorem cut (l : List Std.U64) (order : l.Pairwise (·.val ≤ ·.val)) (t : Nat) :
    ∀ i (h : i < l.length), l[i].val ≤ t ↔ i < l.countP (·.val ≤ t) := by
  induction l with
  | nil => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | cons x xs ih =>
    obtain ⟨least,order⟩ := List.pairwise_cons.mp order
    intro i h
    by_cases le : x.val ≤ t
    · rw [List.countP_cons_of_pos (by simpa using le)]
      cases i with
      | zero => simpa using le
      | succ i => simpa using ih order i (by simpa using h)
    · have none : (x :: xs).countP (·.val ≤ t) = 0 := by
        rw [List.countP_eq_zero]
        intro y mem
        rcases List.mem_cons.mp mem with rfl|mem
        · simpa using le
        · have := least y mem
          simp
          omega
      rw [none]
      cases i with
      | zero => simpa using le
      | succ i =>
        have := least _ (List.getElem_mem (l := xs) (n := i) (by simpa using h))
        simp only [List.getElem_cons_succ]
        omega

private theorem held (l : List Range) (nonempty : ∀ r ∈ l, r.1.val < r.2.1.val) (t : Nat) :
    l.countP (·.1.val ≤ t) = l.countP (·.2.1.val ≤ t) + l.countP (Contains t) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    have := ih fun q h => nonempty q (List.mem_cons_of_mem _ h)
    have := nonempty r List.mem_cons_self
    simp only [List.countP_cons,Contains] at *
    by_cases a : r.1.val ≤ t <;> by_cases b : r.2.1.val ≤ t <;> by_cases c : t < r.2.1.val <;>
      simp [a,b,c] <;> omega

/-- The endpoint lists the index is built with. -/
structure Endpoints (a : AllocatedRanges) (l : List Range) : Prop where
  starts : a.starts.val.Perm (l.map (·.1))
  ends : a.ends.val.Perm (l.map (·.2.1))
  startsSorted : a.starts.val.Pairwise (·.val ≤ ·.val)
  endsSorted : a.ends.val.Pairwise (·.val ≤ ·.val)

private theorem search {F : Type} (f : core.ops.function.FnMut F Std.U64 Bool) (state : F) (t : Nat)
    (call : ∀ x, f.call_mut state x = ok (decide (x.val ≤ t),state)) (v : alloc.vec.Vec Std.U64)
    (order : v.val.Pairwise (·.val ≤ ·.val)) :
    ∃ n, core.slice.Slice.partition_point f v.deref state = ok n ∧ n.val = v.val.countP (·.val ≤ t) := by
  have view : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  apply Straight.result
  apply core.slice.Slice.partition_point.spec f _ state
  · rw [view]
    exact List.countP_le_length
  · intro i h
    rw [call]
    congr 2
    simp only [view] at h ⊢
    exact decide_eq_decide.mpr (cut _ order t i h)

/-- Two searches decide whether exactly one range holds an address. -/
theorem unique_count (a : AllocatedRanges) (l : List Range) (ends : Endpoints a l)
    (nonempty : ∀ r ∈ l, r.1.val < r.2.1.val) (t : Std.U64) :
    AllocatedRanges.unique a t = ok (decide (l.countP (Contains t.val) = 1)) := by
  obtain ⟨b,begun,bv⟩ := search
    AllocatedRanges.unique.closure.Insts.CoreOpsFunctionFnMutTupleShared2U64Bool t t.val (fun _ => rfl)
    a.starts ends.startsSorted
  obtain ⟨e,ended,ev⟩ := search
    AllocatedRanges.unique.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2U64Bool t t.val (fun _ => rfl)
    a.ends ends.endsSorted
  rw [ends.starts.countP_eq,List.countP_map] at bv
  rw [ends.ends.countP_eq,List.countP_map] at ev
  have total := held l nonempty t.val
  have bv : b.val = l.countP (·.1.val ≤ t.val) := bv
  have ev : e.val = l.countP (·.2.1.val ≤ t.val) := ev
  obtain ⟨d,less,wrap,dv⟩ := Straight.minusSize b e (by omega)
  simp only [AllocatedRanges.unique,begun,ended,bind_ok,less,wrap,lift]
  congr 1
  refine decide_eq_decide.mpr ⟨fun h => ?_,fun h => UScalar.eq_of_val_eq ?_⟩
  · have := congrArg UScalar.val h
    simp only [UScalar.ofNatCore_val_eq] at this
    omega
  · simp only [UScalar.ofNatCore_val_eq]
    omega

/-- One past the source section, held at the top of the address space. -/
def finish (source : bald_layout_merge_types.OutputSection) : Std.U64 :=
  core.num.U64.saturating_add source.addr source.size

theorem finish_val (source : bald_layout_merge_types.OutputSection) :
    (finish source).val = min Std.U64.max (source.addr.val + source.size.val) := by
  unfold finish core.num.U64.saturating_add UScalar.saturating_add
  rw [UScalar.max_def]
  change (BitVec.ofNat 64 (min (2 ^ 64 - 1) (source.addr.val + source.size.val))).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  simp [Std.U64.max,Std.U64.numBits]

/-- An index over `l`: sorted endpoints, and a flag for each section alone. -/
structure Index (a : AllocatedRanges) (l : List Range) (outputs : Nat) : Prop extends Endpoints a l where
  nonempty : ∀ r ∈ l, r.1.val < r.2.1.val
  size : a.isolated.val.length = outputs
  flags : ∀ i, a.isolated.val[i]? = some true ↔ ∃ m r, l[m]? = some r ∧ r.2.2.val = i ∧ Alone l m

private theorem alone_count (l : List Range) (m : Nat) (t : Nat) (r : Range) (at_ : l[m]? = some r) (alone : Alone l m)
    (holds : Contains t r) : l.countP (Contains t) = 1 := by
  obtain ⟨q,hq,apart⟩ := alone
  obtain rfl := Option.some.inj (at_.symm.trans hq)
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
  have rest : ∀ n s, l[n]? = some s → n ≠ m → ¬ Contains t s := by
    intro n s hn ne has
    have := apart n s hn ne
    unfold Contains at has holds
    omega
  have split : l = l.take m ++ r :: l.drop (m + 1) := by
    rw [← eq,List.getElem_cons_drop,List.take_append_drop]
  have before : (l.take m).countP (Contains t) = 0 := by
    rw [List.countP_eq_zero]
    intro s mem
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp mem
    have hn' : n < m := by simp at hn; omega
    simpa using rest n _ (List.getElem?_eq_getElem (by omega)) (by omega)
  have after : (l.drop (m + 1)).countP (Contains t) = 0 := by
    rw [List.countP_eq_zero]
    intro s mem
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp mem
    simp only [List.length_drop] at hn
    simpa using rest (m + 1 + n) _ (List.getElem?_eq_getElem (by omega)) (by omega)
  rw [split,List.countP_append,List.countP_cons_of_pos (by simpa using holds),before,after]

private theorem allocated (flags : Std.U64) : (flags &&& 2#u64 != 0#u64) = flags.val.testBit 1 := by
  have h := Nat.and_two_pow flags.val 1
  have v : (flags &&& 2#u64).val = flags.val &&& 2 ^ 1 := UScalar.val_and ..
  rw [h] at v
  cases b : flags.val.testBit 1 <;> simp only [b,Bool.toNat_false,Bool.toNat_true] at v
  · simp only [bne_eq_false_iff_eq]
    exact UScalar.eq_of_val_eq (by simpa using v)
  · simp only [bne_iff_ne]
    intro z
    simp [z] at v

/-- A target has a known offset exactly when the source is allocated, holds
it, and no other allocated range does. -/
theorem local_target (a : AllocatedRanges) (l : List Range) (outputs : Nat) (index : Index a l outputs)
    (output : bald_layout_merge_types.OutputSectionId) (known : output.val < outputs)
    (source : bald_layout_merge_types.OutputSection) (target : Std.U64)
    (owner : source.flags.val.testBit 1 = true → source.addr.val < (finish source).val →
      ∃ n : Std.Usize, n.val = output.val ∧ (source.addr,finish source,n) ∈ l)
    (once : (l.map (·.2.2)).Nodup) :
    ∃ o, AllocatedRanges.local_target_offset a output source target = ok o ∧
      o.map (·.val) = if source.flags.val.testBit 1 = true ∧ source.addr.val ≤ target.val ∧
          target.val < (finish source).val ∧ l.countP (Contains target.val) = 1
        then some (target.val - source.addr.val) else none := by
  have mask : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
    rw [bald_elf_types.SHF_ALLOC]
    exact Straight.shl _ _ (by decide)
  have position : (UScalar.cast .Usize output).val = output.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have := a.isolated.property
    have size := index.size
    scalar_tac
  simp only [AllocatedRanges.local_target_offset,mask,bind_ok,lift,allocated]
  by_cases on : source.flags.val.testBit 1 = true
  swap
  · exact ⟨none,by simp [on,core.bool.Bool.then],by simp [on]⟩
  by_cases above : source.addr.val ≤ target.val
  swap
  · exact ⟨none,by simp [on,show ¬ target ≥ source.addr from above,core.bool.Bool.then],by simp [above]⟩
  by_cases below : target.val < (finish source).val
  swap
  · exact ⟨none,by simp [on,show target ≥ source.addr from above,
      show ¬ target < core.num.U64.saturating_add source.addr source.size from below,core.bool.Bool.then],by simp [below]⟩
  obtain ⟨n,nv,mem⟩ := owner on (by omega)
  obtain ⟨m,lm,at_⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨flag,read,fv⟩ := Straight.result (alloc.vec.Vec.index_usize_spec a.isolated (UScalar.cast .Usize output)
    (by rw [position]; simpa [alloc.vec.Vec.length,index.size] using known))
  have fv : a.isolated.val[output.val]? = some flag := by
    rw [List.getElem?_eq_getElem (by rw [index.size]; exact known),fv]
    simp only [position]
  have sure : flag = true → l.countP (Contains target.val) = 1 := by
    rintro rfl
    obtain ⟨m',r,hr,rn,alone⟩ := (index.flags _).mp fv
    obtain ⟨lm',hr'⟩ := List.getElem?_eq_some_iff.mp hr
    have : m' = m := by
      refine (List.Nodup.getElem_inj_iff once (hi := by simpa using lm') (hj := by simpa using lm)).mp ?_
      apply UScalar.eq_of_val_eq
      simp only [List.getElem_map,at_,hr']
      omega
    subst this
    exact alone_count l m' target.val _ ((List.getElem?_eq_getElem lm).trans (congrArg some at_)) alone ⟨above,below⟩
  obtain ⟨d,less,wrap,dv⟩ := Straight.minus64 target source.addr above
  have decided : (do
      let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) a.isolated (UScalar.cast .Usize output)
      if b1 = true then ok true else AllocatedRanges.unique a target : Result Bool) =
      ok (decide (l.countP (Contains target.val) = 1)) := by
    rw [alloc.vec.Vec.index_slice_index,read,bind_ok]
    cases flag with
    | true => simp [sure rfl]
    | false => simpa using unique_count a l index.toEndpoints index.nonempty target
  refine ⟨if l.countP (Contains target.val) = 1 then some d else none,?_,?_⟩
  · simp only [on,ite_true,show target ≥ source.addr from above,
      show target < core.num.U64.saturating_add source.addr source.size from below,
      bald_layout_merge_types.OutputSectionId.index,bind_ok,decided]
    by_cases one : l.countP (Contains target.val) = 1 <;>
      simp [one,core.bool.Bool.then,less,wrap,lift,
        AllocatedRanges.local_target_offset.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once]
  · by_cases one : l.countP (Contains target.val) = 1 <;> simp [one,on,above,below,dv]

#print axioms local_target
#print axioms isolated_alone
#print axioms unique_count

end VeneerOwner
