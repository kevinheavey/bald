import FrameCount

/-! Where the collector for large links puts the records of each section, and the output record that it finds for a CIE. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_collect bald_eh_frame_collect.bald_layout_script_types bald_eh_frame_collect.bald_input_types
open FrameGather FrameShare FrameCount
namespace FrameStarts

variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-! ## The first record of each section -/

theorem starts_loop (counts : Slice parallel.Counts) (owned : Slice parallel.Owned) (same : counts.val.length = owned.val.length)
    (room : counts.val.length < Std.Usize.max) (at_ : Nat → Nat × Nat)
    (next : ∀ i c o, counts.val[i]? = some c → owned.val[i]? = some o →
      at_ (i+1) = ((at_ i).1+c.fdes.val+o.kept.val.length,(at_ i).2+c.fde_bytes.val+o.bytes.val))
    (few : ∀ i ≤ counts.val.length, (at_ i).1 < 2^32 ∧ (at_ i).2 < 2^64) :
    ∀ (k i : Nat) (v : alloc.vec.Vec (Std.Usize × Std.U64)) (a : Std.Usize) (b : Std.U64), k+i = counts.val.length →
    v.val.map (fun x => (x.1.val,x.2.val)) = (List.range (i+1)).map at_ → (a.val,b.val) = at_ i →
    ∃ w, parallel.starts_loop ⟨⟨counts,i⟩,⟨owned,i⟩⟩ v a b = ok w ∧
      w.val.map (fun x => (x.1.val,x.2.val)) = (List.range (counts.val.length+1)).map at_ := by
  intro k
  induction k with
  | zero =>
    intro i v a b len is _
    refine ⟨v,LoopRounds.last ?_,by rw [is,← len,Nat.zero_add]⟩
    simp only [parallel.starts_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      LoopRounds.noItem counts i (List.drop_eq_nil_of_le (by omega)),bind_ok,uncurry]
  | succ k ih =>
    intro i v a b len is start
    have inside : i < counts.val.length := by omega
    obtain ⟨step,_,_⟩ := LoopRounds.item counts i _ _ (List.drop_eq_getElem_cons inside)
    obtain ⟨step',_,_⟩ := LoopRounds.item owned i _ _ (List.drop_eq_getElem_cons (by omega))
    have sum := next i _ _ (List.getElem?_eq_getElem inside) (List.getElem?_eq_getElem (by omega))
    have small := few (i+1) (by omega)
    have big := Std.Usize.bounds_eq
    generalize counts.val[i] = c at *
    generalize owned.val[i] = o at *
    rw [sum] at small
    simp only [← start] at small sum
    have long := congrArg List.length is
    simp only [List.length_map,List.length_range] at long
    have least : 2^32 ≤ Std.Usize.max+1 := by scalar_tac
    obtain ⟨x,add,wrap,isx⟩ := Straight.plusSize c.fdes (alloc.vec.Vec.len o.kept) (by simp; omega)
    have isx : x.val = c.fdes.val+o.kept.val.length := by simpa using isx
    obtain ⟨a',add',wrap',isa⟩ := Straight.plusSize a x (by omega)
    obtain ⟨y,addy,wrapy,isy⟩ := Straight.plus64 c.fde_bytes o.bytes (by simp [Std.U64.max,Std.U64.numBits]; omega)
    obtain ⟨b',addb,wrapb,isb⟩ := Straight.plus64 b y (by simp [Std.U64.max,Std.U64.numBits]; omega)
    obtain ⟨w,grow,more⟩ := push v (a',b') (by omega)
    have now : (a'.val,b'.val) = at_ (i+1) := by rw [sum]; apply Prod.ext <;> simp only <;> omega
    obtain ⟨z,run,all⟩ := ih (i+1) w a' b' (by omega) (by rw [more,List.map_append,is,List.range_succ (n := i+1),List.map_append]; simp [now]) now
    refine ⟨z,(LoopRounds.more ?_).trans run,all⟩
    have pure_ {α : Type} (x : α) : lift x = ok x := rfl
    have both := And.intro (And.intro (And.intro add wrap) (And.intro add' wrap')) (And.intro (And.intro (And.intro addy wrapy) (And.intro addb wrapb)) @pure_)
    simp only [parallel.starts_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,step',bind_ok,uncurry,both,grow]

theorem starts (counts : Slice parallel.Counts) (owned : Slice parallel.Owned) (same : counts.val.length = owned.val.length)
    (room : counts.val.length < Std.Usize.max) (at_ : Nat → Nat × Nat) (zero : at_ 0 = (0,0))
    (next : ∀ i c o, counts.val[i]? = some c → owned.val[i]? = some o →
      at_ (i+1) = ((at_ i).1+c.fdes.val+o.kept.val.length,(at_ i).2+c.fde_bytes.val+o.bytes.val))
    (few : ∀ i ≤ counts.val.length, (at_ i).1 < 2^32 ∧ (at_ i).2 < 2^64) :
    ∃ w, parallel.starts counts owned = ok w ∧ w.val.length = counts.val.length+1 ∧
      ∀ i ≤ counts.val.length, ∃ x, w.val[i]? = some x ∧ x.1.val = (at_ i).1 ∧ x.2.val = (at_ i).2 := by
  obtain ⟨n,add,wrap,_⟩ := Straight.plusSize (Slice.len counts) 1#usize (by simp; omega)
  obtain ⟨v,grow,more⟩ := push (alloc.vec.Vec.with_capacity (Std.Usize × Std.U64) n) (0#usize,0#u64)
    (by simp [alloc.vec.Vec.with_capacity]; omega)
  obtain ⟨w,run,is⟩ := starts_loop counts owned same room at_ next few counts.val.length 0 v 0#usize 0#u64 rfl
    (by rw [more]; simp [alloc.vec.Vec.with_capacity,zero]) (by simp [zero])
  refine ⟨w,?_,by simpa using congrArg List.length is,fun i le => ?_⟩
  · have pure_ {α : Type} (x : α) : lift x = ok x := rfl
    have both := And.intro (And.intro add wrap) @pure_
    simp only [parallel.starts,both,bind_ok,grow,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    exact run
  · have := congrArg (·[i]?) is
    simp only [List.getElem?_map,List.getElem?_range (show i < counts.val.length+1 by omega),Option.map_some] at this
    obtain ⟨x,there,eq⟩ := Option.map_eq_some_iff.mp this
    exact ⟨x,there,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

/-! ## The output record of a CIE -/

theorem number (n : Std.Usize) (h : n.val < 2^32) : ∃ id : Std.U32, EhFrameFragmentId.try_from_usize n = ok (some id) ∧ id.val = n.val := by
  obtain ⟨c,run,is⟩ : ∃ c : Std.U32, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Ok c) ∧ c.val = n.val := by
    unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
    split <;> rename_i h'
    · refine ⟨_,rfl,?_⟩
      have fits := UScalar.cast_inBounds_spec (src_ty := .Usize) (tgt_ty := .U32) n (by scalar_tac)
      simpa only [lift,WP.spec_ok] using fits
    · exact absurd h' (by scalar_tac)
  refine ⟨c,?_,is⟩
  simp only [EhFrameFragmentId.try_from_usize,run,bind_ok,core.result.Result.ok,core.option.Try.branch]

theorem fragment (counts : Slice parallel.Counts) (owned : Slice parallel.Owned) (starts : Slice (Std.Usize × Std.U64)) (p : Std.Usize × Std.Usize)
    {c : parallel.Counts} {o : parallel.Owned} {start : Std.Usize × Std.U64} {row : Std.Usize × Std.U32}
    (hc : counts.val[p.1.val]? = some c) (ho : owned.val[p.1.val]? = some o) (hs : starts.val[p.1.val]? = some start)
    (hr : c.cies.val[p.2.val]? = some row) (mine : Nat → Bool) (n : Nat) (kept : o.kept.val.map (·.val) = first mine 0 n) (le : p.2.val ≤ n)
    (few : start.1.val+row.1.val+(first mine 0 p.2.val).length < 2^32) :
    ∃ id, parallel.fragment counts owned starts p = ok (.Ok id) ∧ id.val = start.1.val+row.1.val+(first mine 0 p.2.val).length := by
  have least : 2^32 ≤ Std.Usize.max+1 := by scalar_tac
  obtain ⟨sec,ordinal⟩ := p
  simp only at hc ho hs hr le few ⊢
  have same : (alloc.vec.Vec.deref o.kept).val = o.kept.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  rw [← same] at kept
  have long := congrArg List.length kept
  simp only [List.length_map] at long
  have less : (first mine 0 ordinal.val).length ≤ (alloc.vec.Vec.deref o.kept).val.length := by
    rw [long]
    have := first_split mine n ordinal.val le
    by_contra out
    unfold first at out
    have cut : (List.range' 0 ordinal.val).Sublist (List.range' 0 n) := by
      have := List.range'_append (s := 0) (m := ordinal.val) (n := n-ordinal.val) (step := 1)
      rw [Nat.one_mul,Nat.zero_add,Nat.add_sub_cancel' le] at this
      rw [← this]; exact List.sublist_append_left _ _
    exact out ((cut.filter mine).length_le)
  obtain ⟨e,search,ise⟩ := Straight.result (core.slice.Slice.partition_point.spec
    parallel.fragment.closure.Insts.CoreOpsFunctionFnMutTupleShared4UsizeBool (alloc.vec.Vec.deref o.kept) ordinal (first mine 0 ordinal.val).length less (by
      intro i hi
      simp only [parallel.fragment.closure.Insts.CoreOpsFunctionFnMutTupleShared4UsizeBool.call_mut]
      congr 2
      have hi' : i < (first mine 0 n).length := by rw [← long]; exact hi
      have := first_split mine n ordinal.val le i hi'
      simp only [← kept,List.getElem_map] at this
      exact decide_eq_decide.mpr ((UScalar.lt_equiv _ _).trans this)))
  obtain ⟨x,add,wrap,isx⟩ := Straight.plusSize start.1 row.1 (by omega)
  obtain ⟨y,add',wrap',isy⟩ := Straight.plusSize x e (by omega)
  obtain ⟨id,run,is⟩ := number y (by omega)
  refine ⟨id,?_,by omega⟩
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro add wrap) (And.intro (And.intro add' wrap') @pure_)
  simp only [parallel.fragment,uncurry,at_slice ho,at_slice hc,at_slice hs,bind_ok,search,at_vec hr,both,run,core.option.Option.ok_or_else]

theorem link_loop (sec : Std.Usize) (counts : Slice parallel.Counts) (owned : Slice parallel.Owned) (starts : Slice (Std.Usize × Std.U64))
    (Q : Nat → Std.U32 → Prop) (all : Slice (Std.Usize × Std.Usize))
    (finds : ∀ (j : Nat) (p : Std.Usize × Std.Usize), all.val[j]? = some p → ∃ id, parallel.fragment counts owned starts p = ok (.Ok id) ∧ Q j id) :
    ∀ (ps : List (Std.Usize × Std.Usize)) (n : Std.Usize) (v : alloc.vec.Vec (Std.U32 × Bool)), all.val.drop n.val = ps → v.val.length = n.val →
    (∀ (j : Nat) x, v.val[j]? = some x → ∃ p, all.val[j]? = some p ∧ Q j x.1 ∧ x.2 = decide (spot p = (sec.val,j))) →
    n.val ≤ all.val.length →
    ∃ w, parallel.link_loop ⟨⟨all,n.val⟩,n⟩ sec counts owned starts v = ok (.Ok w) ∧ w.val.length = all.val.length ∧
      ∀ (j : Nat) x, w.val[j]? = some x → ∃ p, all.val[j]? = some p ∧ Q j x.1 ∧ x.2 = decide (spot p = (sec.val,j)) := by
  intro ps
  induction ps with
  | nil =>
    intro n v at_ long good _
    have past : all.val.length ≤ n.val := by simpa using at_
    exact ⟨v,LoopRounds.last (by simp only [parallel.link_loop.body,FrameCount.noItem all n at_,bind_ok,uncurry]),by omega,good⟩
  | cons p ps ih =>
    intro n v at_ long good _
    obtain ⟨n',isn,step,rest⟩ := FrameCount.item all n p ps at_
    have inside : n.val < all.val.length := by
      by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at at_; cases at_
    have here : all.val[n.val]? = some p := by
      have := congrArg List.head? at_; simpa [List.head?_drop] using this
    have room := all.property
    obtain ⟨id,run,q⟩ := finds _ p here
    have test : core.tuple.PartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize p (sec,n) = ok (decide (spot p = (sec.val,n.val))) := by
      obtain ⟨a,b⟩ := p
      simp only [core.tuple.PartialEqPair.eq,spot]
      by_cases x : a = sec <;> by_cases y : b = n <;> simp [x,y,← UScalar.eq_equiv]
    obtain ⟨w,grow,more⟩ := push v (id,decide (spot p = (sec.val,n.val))) (by omega)
    obtain ⟨z,later,len,all_⟩ := ih n' w rest (by rw [more]; simp; omega) (by
      intro j x h
      rw [more] at h
      rcases Nat.lt_or_ge j n.val with lt | ge
      · exact good j x (by rwa [List.getElem?_append_left (by omega)] at h)
      · rw [List.getElem?_append_right (by omega)] at h
        obtain ⟨e,rfl⟩ : j-v.val.length = 0 ∧ (id,decide (spot p = (sec.val,n.val))) = x := by
          cases k : j-v.val.length <;> simp [k] at h; exact ⟨rfl,h⟩
        obtain rfl : j = n.val := by omega
        exact ⟨p,here,q,rfl⟩) (by omega)
    refine ⟨z,(LoopRounds.more ?_).trans later,len,all_⟩
    simp only [parallel.link_loop.body,step,bind_ok,uncurry,run,core.result.Result.Insts.CoreOpsTry.branch,test,grow]

/-- What `link` returns, if `Q j` holds for the output record that `fragment` returns for the owner of CIE `j`. -/
theorem link (sec : Std.Usize) (counts : Slice parallel.Counts) (owned : Slice parallel.Owned) (starts : Slice (Std.Usize × Std.U64))
    (Q : Nat → Std.U32 → Prop) (all : Slice (Std.Usize × Std.Usize))
    (finds : ∀ (j : Nat) (p : Std.Usize × Std.Usize), all.val[j]? = some p → ∃ id, parallel.fragment counts owned starts p = ok (.Ok id) ∧ Q j id) :
    ∃ w, parallel.link sec all counts owned starts = ok (.Ok w) ∧ w.val.length = all.val.length ∧
      ∀ (j : Nat) x, w.val[j]? = some x → ∃ p, all.val[j]? = some p ∧ Q j x.1 ∧ x.2 = decide (spot p = (sec.val,j)) := by
  obtain ⟨w,run,good⟩ := link_loop sec counts owned starts Q all finds all.val 0#usize (alloc.vec.Vec.with_capacity _ (Slice.len all)) rfl
    (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) (by simp)
  refine ⟨w,?_,good⟩
  simp only [parallel.link,core.slice.Slice.iter,bind_ok,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  exact run

#print axioms starts
#print axioms fragment
end FrameStarts
