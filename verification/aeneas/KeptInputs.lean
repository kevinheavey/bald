import InputDedup
import Straight

/-! Removing inputs keeps every other one in order, and moves each boundary back past the removed
inputs before it. -/
open Aeneas Aeneas.Std Result
namespace bald_input_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- How many of the first `n` inputs stay. -/
def kept (removed : List Std.Usize) (n : Nat) : Nat := ((List.range n).filter (· ∉ removed.map (·.val))).length

/-- How many removed inputs come before `n`. -/
def gone (removed : List Std.Usize) (n : Nat) : Nat := removed.countP (·.val < n)

abbrev Sorted (removed : List Std.Usize) : Prop := removed.Pairwise (·.val < ·.val)

theorem gone_kept (removed : List Std.Usize) (sorted : Sorted removed) (n : Nat) :
    gone removed n + kept removed n = n := by
  have nodup : (removed.map (·.val)).Nodup := by
    rw [List.Nodup,List.pairwise_map]; exact sorted.imp (fun h => Nat.ne_of_lt h)
  have same : ((List.range n).filter (· ∈ removed.map (·.val))).Perm ((removed.map (·.val)).filter (· < n)) := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (nodup.filter _)]
    intro a; simp [and_comm]
  have count : gone removed n = ((List.range n).filter (· ∈ removed.map (·.val))).length := by
    rw [same.length_eq,gone,List.filter_map,List.length_map,List.countP_eq_length_filter]; rfl
  have all := List.length_eq_countP_add_countP (l := List.range n) (· ∈ removed.map (·.val))
  rw [count,kept,← List.countP_eq_length_filter,← List.countP_eq_length_filter]
  simpa using all.symm

theorem below (removed : List Std.Usize) (sorted : Sorted removed) (n i : Nat) (h : i < removed.length) :
    removed[i].val < n ↔ i < gone removed n := by
  induction removed generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    have tail := List.pairwise_cons.mp sorted
    by_cases small : x.val < n
    · have g : gone (x :: xs) n = gone xs n + 1 := by simp [gone,small]
      cases i with
      | zero => simp [small,g]
      | succ i => rw [g]; simpa using ih tail.2 i (by simpa using h)
    · have none_ : gone (x :: xs) n = 0 := by
        rw [gone,List.countP_eq_zero]
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simpa using small
        · have := tail.1 y hy; simp; omega
      rw [none_]
      constructor
      · intro lt
        cases i with
        | zero => exact absurd lt small
        | succ i =>
          have := tail.1 _ (List.getElem_mem (by simpa using h : i < xs.length))
          simp at lt; omega
      · intro h; omega

theorem gone_le (removed : List Std.Usize) (n : Nat) : gone removed n ≤ removed.length := List.countP_le_length

/-- A boundary after the removal. -/
def boundary (removed : List Std.Usize) (sorted : Sorted removed) (p : Std.U32) : Std.U32 :=
  UScalar.ofNatCore (kept removed p.val) (by have := gone_kept removed sorted p.val; have := p.hBounds; omega)

theorem boundary_val (removed : List Std.Usize) (sorted : Sorted removed) (p : Std.U32) :
    (boundary removed sorted p).val = kept removed p.val := by simp [boundary]

theorem search (removed : Slice Std.Usize) (sorted : Sorted removed.val) (p : Std.U32) :
    ∃ cut, core.slice.Slice.partition_point shift_positions.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool
      removed (UScalar.cast .Usize p) = ok cut ∧ (UScalar.cast .U32 cut).val = gone removed.val p.val := by
  have wide : (UScalar.cast .Usize p).val = p.val := by simp
  obtain ⟨cut,run,v⟩ := Straight.result (core.slice.Slice.partition_point.spec
    shift_positions.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool removed (UScalar.cast .Usize p)
    (gone removed.val p.val) (gone_le _ _) (by
      intro i hi
      have := below removed.val sorted p.val i hi
      simp only [shift_positions.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool.call_mut,UScalar.lt_equiv,wide,this]))
  refine ⟨cut,run,?_⟩
  have := gone_kept removed.val sorted p.val
  have := p.hBounds
  rw [UScalar.cast_val_eq,v]
  exact Nat.mod_eq_of_lt (by omega)

theorem body (removed : Slice Std.Usize) (sorted : Sorted removed.val) (iter : core.slice.iter.IterMut Std.U32)
    (back : core.slice.iter.IterMut Std.U32 → core.slice.iter.IterMut Std.U32) :
    shift_positions_loop.body removed iter back =
      core.slice.iter.IterMut.updateBody (fun p => ok (boundary removed.val sorted p)) iter back := by
  unfold shift_positions_loop.body core.slice.iter.IterMut.updateBody
  fcongr 1
  funext ⟨o,i,b⟩
  cases o with
  | none => rfl
  | some p =>
    obtain ⟨cut,found,v⟩ := search removed sorted p
    have all := gone_kept removed.val sorted p.val
    obtain ⟨q,run,wrap,qv⟩ := Straight.minus32 p (UScalar.cast .U32 cut) (by omega)
    obtain rfl : boundary removed.val sorted p = q := by
      apply UScalar.eq_of_val_eq; rw [boundary_val,qv]; omega
    refine (Straight.pass rfl _).trans ((Straight.pass found _).trans ((Straight.pass rfl _).trans ?_))
    refine (Straight.pass (by first | exact run | exact congrArg ok wrap) _).trans ?_
    symm
    exact Straight.pass (x := boundary removed.val sorted p) rfl _

/-- Every boundary becomes the number of kept inputs before it, in whatever order the boundaries are. -/
theorem boundaries_follow_the_kept_inputs (positions : Slice Std.U32) (removed : Slice Std.Usize)
    (sorted : Sorted removed.val) :
    ∃ out, shift_positions positions removed = ok out ∧
      out.val.map (·.val) = positions.val.map (fun p => kept removed.val p.val) := by
  obtain ⟨last,run,size,each⟩ := Straight.result (core.slice.iter.IterMut.loop_updateBody.spec
    (fun p => ok (boundary removed.val sorted p)) (fun _ p q => q = boundary removed.val sorted p)
    (fun i b => shift_positions_loop.body removed i b) ⟨positions,0⟩ rfl (by simp) (body removed sorted))
  refine ⟨last.slice,?_,?_⟩
  · unfold shift_positions
    refine (Straight.pass rfl _).trans ?_
    exact Straight.pass run _
  · apply List.ext_getElem
    · simpa using size
    · intro i h g
      have h : i < positions.val.length := by simpa using g
      have k : i < last.slice.val.length := by simp at size; omega
      have := each i h
      simp only [getElem!_pos positions.val i h,getElem!_pos last.slice.val i k] at this
      simp [this,boundary_val]

/-- Which of the next `n` inputs stay. -/
def flags : Nat → Survivors → Result (List Bool × Survivors)
  | 0, s => ok ([],s)
  | n + 1, s => do
    let (b,s) ← Survivors.keep s
    let (bs,s) ← flags n s
    ok (b :: bs,s)

theorem keep (removed : Slice Std.Usize) (sorted : Sorted removed.val) (i next : Std.Usize)
    (at_ : next.val = gone removed.val i.val) (room : i.val < Usize.max) :
    ∃ j n, Survivors.keep ⟨removed,i,next⟩ = ok (decide (i.val ∉ removed.val.map (·.val)),⟨removed,j,n⟩) ∧
      j.val = i.val + 1 ∧ n.val = gone removed.val j.val := by
  have bound := gone_le removed.val i.val
  have size := removed.property
  obtain ⟨j,jr,jw,jv⟩ := Straight.plusSize i 1#usize (by simpa using room)
  have jv : j.val = i.val + 1 := by simpa using jv
  have split : gone removed.val j.val = gone removed.val i.val + if i.val ∈ removed.val.map (·.val) then 1 else 0 := by
    have a := gone_kept removed.val sorted i.val
    have b := gone_kept removed.val sorted j.val
    have : kept removed.val j.val = kept removed.val i.val + if i.val ∈ removed.val.map (·.val) then 0 else 1 := by
      rw [kept,kept,jv,List.range_succ,List.filter_append,List.length_append]
      by_cases m : i.val ∈ removed.val.map (·.val) <;> simp only [List.filter_cons,List.filter_nil,m] <;> simp
    split <;> simp_all <;> omega
  have hit : i.val ∈ removed.val.map (·.val) ↔ ∃ h : next.val < removed.val.length, removed.val[next.val] = i := by
    constructor
    · intro m
      have more : gone removed.val i.val < gone removed.val j.val := by rw [split]; simp [m]
      have small : next.val < removed.val.length := by have := gone_le removed.val j.val; omega
      refine ⟨small,UScalar.eq_of_val_eq ?_⟩
      have up := (below removed.val sorted j.val next.val small).mpr (by omega)
      have down := mt (below removed.val sorted i.val next.val small).mp (by omega)
      omega
    · rintro ⟨h,e⟩
      exact List.mem_map.mpr ⟨_,List.getElem_mem h,congrArg _ e⟩
  have step (b : Bool) (fit : next.val + b.toNat ≤ Usize.max) : ∃ n : Std.Usize,
      next + core.convert.num.FromUsizeBool.from b = ok n ∧
      Std.Usize.wrapping_add next (core.convert.num.FromUsizeBool.from b) = n ∧ n.val = next.val + b.toNat := by
    have v : (core.convert.num.FromUsizeBool.from b).val = b.toNat := by cases b <;> simp [core.convert.num.FromUsizeBool.from]
    obtain ⟨n,r,w,h⟩ := Straight.plusSize next (core.convert.num.FromUsizeBool.from b) (by rw [v]; exact fit)
    exact ⟨n,r,w,by rw [h,v]⟩
  have finish (b : Bool) (test : (if next ≥ Slice.len removed then ok true else do
        let i1 ← Slice.index_usize removed next
        ok (i1 != i)) = ok b) (is : b = decide (i.val ∉ removed.val.map (·.val))) :
      ∃ j n, Survivors.keep ⟨removed,i,next⟩ = ok (decide (i.val ∉ removed.val.map (·.val)),⟨removed,j,n⟩) ∧
        j.val = i.val + 1 ∧ n.val = gone removed.val j.val := by
    have fit : next.val + (!b).toNat ≤ Usize.max := by
      cases b with
      | true => simp; omega
      | false =>
        obtain ⟨h,_⟩ := hit.mp (by simpa using is)
        simp; omega
    obtain ⟨n,nr,nw,nv⟩ := step (!b) fit
    refine ⟨j,n,?_,jv,?_⟩
    · unfold Survivors.keep
      rw [← is]
      refine (Straight.pass test _).trans ((Straight.pass rfl _).trans ?_)
      have same : (decide (¬ b = true)) = !b := by cases b <;> rfl
      simp only [same]
      refine (Straight.pass (x := n) (by first | exact nr | exact congrArg ok nw) _).trans ?_
      exact Straight.pass (x := j) (by first | exact jr | exact congrArg ok jw) _
    · rw [nv,split,at_,is]
      by_cases m : i.val ∈ removed.val.map (·.val) <;> simp only [m,not_true,not_false_iff,decide_true,decide_false] <;> rfl
  by_cases past : next.val < removed.val.length
  · have low : ¬ next ≥ Slice.len removed := by simp [UScalar.le_equiv]; exact past
    obtain ⟨x,read,xv⟩ := Straight.result (Slice.index_usize_spec removed next past)
    refine finish (x != i) ?_ ?_
    · rw [ite_eq_right low]; exact Straight.pass read _
    · have : i.val ∈ removed.val.map (·.val) ↔ x = i := by
        rw [hit]; constructor
        · rintro ⟨h,e⟩; rw [xv]; exact e
        · intro e; exact ⟨past,by rw [← e,xv]⟩
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq,this,bne_iff_ne,ne_eq]
  · have high : next ≥ Slice.len removed := by simp [UScalar.le_equiv]; omega
    refine finish true (ite_eq_left high) ?_
    have : i.val ∉ removed.val.map (·.val) := fun m => past (hit.mp m).1
    simp only [this,not_false_iff,decide_true]

/-- The pass over the inputs keeps exactly the ones that were not removed. -/
theorem only_the_removed_inputs_go (removed : Slice Std.Usize) (sorted : Sorted removed.val) (n : Nat)
    (room : n ≤ Usize.max) :
    ∃ s, flags n ⟨removed,0#usize,0#usize⟩ =
      ok ((List.range n).map (fun i => decide (i ∉ removed.val.map (·.val))),s) := by
  suffices all : ∀ n (i next : Std.Usize), next.val = gone removed.val i.val → i.val + n ≤ Usize.max →
      ∃ s, flags n ⟨removed,i,next⟩ = ok ((List.range' i.val n).map (fun i => decide (i ∉ removed.val.map (·.val))),s) by
    have := all n 0#usize 0#usize (by simp [gone]) (by simpa using room)
    simpa [List.range_eq_range'] using this
  intro n
  induction n with
  | zero => intro i next _ _; exact ⟨_,rfl⟩
  | succ n ih =>
    intro i next at_ room
    obtain ⟨j,m,run,jv,mv⟩ := keep removed sorted i next at_ (by omega)
    obtain ⟨s,rest⟩ := ih j m mv (by omega)
    refine ⟨s,?_⟩
    simp only [flags,run,rest,bind_ok,uncurry,List.range'_succ,List.map_cons,jv]

/-- A library that an earlier input provides goes. The provider becomes needed when the repeat is, under LLD's rules. -/
theorem repeats_go_and_force_their_provider (provider : Option Std.Usize) (as_needed lld : Bool)
    (forced : alloc.vec.Vec Std.Usize) (room : forced.val.length < Usize.max) :
    ∃ out, keep_library provider as_needed lld forced = ok (provider.isNone,out) ∧
      out.val = forced.val ++ if lld && !as_needed then provider.toList else [] := by
  cases provider with
  | none => exact ⟨forced,rfl,by simp⟩
  | some first =>
    cases lld
    · exact ⟨forced,rfl,by simp⟩
    · cases as_needed
      · obtain ⟨out,run,v⟩ := Straight.result (alloc.vec.Vec.push_spec forced first (by simpa using room))
        exact ⟨out,by simp [keep_library,run],by simpa using v⟩
      · exact ⟨forced,rfl,by simp⟩

def dropped : Slice Std.Usize := .from [1#usize,3#usize] (by simp; scalar_tac)
theorem dropped_sorted : Sorted dropped.val := by rw [dropped,Slice.from_val]; simp

/-- Inputs 1 and 3 of 5 go, so that boundaries 2 and 4 become 1 and 2. -/
theorem two_gone : ∃ out, shift_positions (.from [2#u32,4#u32] (by simp; scalar_tac)) dropped = ok out ∧ out.val.map (·.val) = [1,2] := by
  obtain ⟨out,run,is⟩ := boundaries_follow_the_kept_inputs (.from [2#u32,4#u32] (by simp; scalar_tac)) dropped dropped_sorted
  refine ⟨out,run,is.trans ?_⟩
  rw [dropped,Slice.from_val,Slice.from_val]
  decide

theorem others_stay : ∃ s, flags 5 ⟨dropped,0#usize,0#usize⟩ = ok ([true,false,true,false,true],s) := by
  obtain ⟨s,run⟩ := only_the_removed_inputs_go dropped dropped_sorted 5 (by scalar_tac)
  refine ⟨s,run.trans ?_⟩
  rw [dropped,Slice.from_val]
  rfl

#print axioms boundaries_follow_the_kept_inputs
#print axioms only_the_removed_inputs_go
#print axioms repeats_go_and_force_their_provider
end bald_input_dedup
