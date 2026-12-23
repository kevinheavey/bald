import PeIncrGaps
import Straight
import ScanOn

/-! A cold gap can hold new contents only if no pinned definition had its address there, whether the pins are searched one
by one or in a sorted copy. -/
open Aeneas Aeneas.Std Result bald_pe_incr_gaps bald_pe_incr_model
namespace GapPins
set_option linter.unusedSimpArgs false

/-- A test that holds on the first elements of a sorted list holds on exactly the ones that `takeWhile` keeps. -/
theorem split {T : Type} (f : T → Nat) (k : Nat) (l : List T) (sorted : l.Pairwise (f · ≤ f ·)) :
    ∀ i (h : i < l.length), decide (f l[i] < k) = decide (i < (l.takeWhile (fun x => decide (f x < k))).length) := by
  induction l with
  | nil => intro i h; simp at h
  | cons x l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    intro i h
    by_cases lt : f x < k
    · rw [List.takeWhile_cons_of_pos (by simpa using lt)]
      cases i with
      | zero => simp [lt]
      | succ i => simpa using ih rest i (by simpa using h)
    · rw [List.takeWhile_cons_of_neg (by simpa using lt)]
      cases i with
      | zero => simp [lt]
      | succ i =>
        have h' : i < l.length := by simpa using h
        have := first l[i] (List.getElem_mem h')
        simp; omega

/-- Where the gap starts. A gap in no output of the image starts at zero. -/
def start (s : SectionState) (outputs : List OutputState) : Nat :=
  (outputs[s.out.val]?).elim 0 fun o => o.rva.val + s.off.val

theorem eligible_exact {σ : Type} [Foreign σ] (s : SectionState) (pinned : Slice Pinned) (sorted : Option (Slice Std.U64)) (outputs : Slice OutputState)
    (fits : start s outputs.val + s.capacity.val ≤ Std.U64.max)
    (copy : ∀ v ∈ sorted, v.val.Pairwise (·.val ≤ ·.val) ∧ ∀ x, x ∈ v.val ↔ ∃ p ∈ pinned.val, p.rva = x) :
    FreeGap.eligible s pinned sorted outputs =
      ok (decide (∀ p ∈ pinned.val, ¬ (start s outputs.val ≤ p.rva.val ∧ p.rva.val < start s outputs.val + s.capacity.val))) := by
  obtain ⟨a,first,av⟩ : ∃ a : Std.U64, (do
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice OutputState) outputs (UScalar.cast .Usize s.out)
      core.option.Option.map_or FreeGap.eligible.closure.Insts.CoreOpsFunctionFnOnceTupleShared4OutputStateU64 o 0#u64 s) = ok a ∧
        a.val = start s outputs.val := by
    have cv : (UScalar.cast .Usize s.out).val = s.out.val := by simp
    have look : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice OutputState) outputs (UScalar.cast .Usize s.out) =
        ok outputs.val[s.out.val]? := by
      rw [← cv]; rfl
    unfold start at fits ⊢
    rw [look]
    cases h : outputs.val[s.out.val]? with
    | none => exact ⟨0#u64,by simp [core.option.Option.map_or],rfl⟩
    | some o =>
      rw [h] at fits
      simp only [Option.elim] at fits
      obtain ⟨z,add,wrap,zv⟩ := Straight.plus64 o.rva s.off (by omega)
      exact ⟨z,by simp only [bind_ok,core.option.Option.map_or,FreeGap.eligible.closure.Insts.CoreOpsFunctionFnOnceTupleShared4OutputStateU64.call_once,add,wrap,lift],zv⟩
  rw [← av] at fits ⊢
  obtain ⟨look,held⟩ : ∃ o, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice OutputState) outputs (UScalar.cast .Usize s.out) = ok o :=
    ⟨_,rfl⟩
  have whole : ∀ copy, FreeGap.eligible s pinned copy outputs = (do
      let start ← ok a
      match copy with
      | none => do
        let i1 ← core.slice.Slice.iter pinned
        let (b,_) ← core.slice.iter.IteratorSliceIter.any FreeGap.eligible.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4PinnedBool i1 (start,s)
        ok (¬ b)
      | some pins => do
        let at_ ← core.slice.Slice.partition_point FreeGap.eligible.closure_2.Insts.CoreOpsFunctionFnMutTupleShared5U64Bool pins start
        let o1 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64) pins at_
        core.option.Option.is_none_or FreeGap.eligible.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared4U64Bool o1 (start,s)) := by
    intro copy
    unfold FreeGap.eligible
    simp only [lift,bind_ok]
    rw [show (core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice OutputState) outputs (UScalar.cast .Usize s.out)) = ok look from held] at first ⊢
    simp only [bind_ok] at first ⊢
    rw [first,bind_ok]
    cases copy <;> rfl
  rw [whole]
  simp only [bind_ok]
  obtain ⟨e,add,wrap,ev⟩ := Straight.plus64 a s.capacity fits
  cases sorted with
  | none =>
    obtain ⟨j,run⟩ := ScanOn.any FreeGap.eligible.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4PinnedBool (a,s)
      (fun p => decide (a.val ≤ p.rva.val ∧ p.rva.val < a.val + s.capacity.val)) pinned (by
        intro p _
        dsimp only [FreeGap.eligible.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4PinnedBool]
        unfold FreeGap.eligible.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4PinnedBool.call_mut
        simp only [add,wrap,lift,bind_ok,uncurry,ScanOn.within,ev])
    simp only [core.slice.Slice.iter,run,bind_ok,uncurry]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp
  | some pins =>
    obtain ⟨ordered,same⟩ := copy pins rfl
    obtain ⟨l,lv⟩ : ∃ l, l = pins.val := ⟨_,rfl⟩
    have within : (l.takeWhile (fun x => decide (x.val < a.val))).length ≤ l.length := (List.takeWhile_sublist _).length_le
    rw [← lv] at ordered same
    have side := split (fun x : Std.U64 => x.val) a.val l ordered
    generalize (l.takeWhile (fun x => decide (x.val < a.val))).length = cut at within side
    obtain ⟨at_,run,pos⟩ := Straight.result (core.slice.Slice.partition_point.spec
      FreeGap.eligible.closure_2.Insts.CoreOpsFunctionFnMutTupleShared5U64Bool pins a cut (by rw [← lv]; exact within)
      (fun i hi => by
        subst lv
        change ok (decide (pins.val[i].val < a.val),a) = _
        rw [side i hi]))
    have look : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64) pins at_ = ok l[cut]? := by rw [← pos,lv]; rfl
    simp only [run,look,bind_ok]
    have scan : (∀ p ∈ pinned.val, ¬ (a.val ≤ p.rva.val ∧ p.rva.val < a.val + s.capacity.val)) ↔
        ∀ i (h : i < l.length), ¬ (a.val ≤ l[i].val ∧ l[i].val < a.val + s.capacity.val) := by
      constructor
      · intro h i hi
        obtain ⟨p,hp,eq⟩ := (same l[i]).mp (List.getElem_mem hi)
        rw [← eq]; exact h p hp
      · intro h p hp
        obtain ⟨i,hi,eq⟩ := List.getElem_of_mem ((same p.rva).mpr ⟨p,hp,rfl⟩)
        rw [← eq]; exact h i hi
    by_cases more : cut < l.length
    · have ge : a.val ≤ l[cut].val := by
        have := side cut more
        simp only [Nat.lt_irrefl,decide_false,decide_eq_false_iff_not] at this
        omega
      obtain ⟨d,sub,wrap,dv⟩ := Straight.minus64 l[cut] a ge
      rw [List.getElem?_eq_getElem more]
      simp only [core.option.Option.is_none_or,FreeGap.eligible.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared4U64Bool.call_once,
        uncurry,sub,wrap,lift,bind_ok]
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq,scan]
      change s.capacity.val ≤ d.val ↔ _
      constructor
      · intro far i hi ⟨lo,up⟩
        have := side i hi
        have : cut ≤ i := by
          by_contra no
          simp only [show i < cut by omega,decide_true,decide_eq_true_eq] at this
          omega
        have : l[cut].val ≤ l[i].val := by
          rcases Nat.eq_or_lt_of_le this with rfl | lt
          · exact Nat.le_refl _
          · exact List.pairwise_iff_getElem.mp ordered cut i more hi lt
        omega
      · intro h
        have := h cut more
        omega
    · rw [List.getElem?_eq_none (by omega)]
      simp only [core.option.Option.is_none_or]
      congr 1
      symm
      rw [decide_eq_true_eq,scan]
      intro i hi ⟨lo,_⟩
      have := side i hi
      simp only [show i < cut by omega,decide_true,decide_eq_true_eq] at this
      omega

#print axioms eligible_exact
end GapPins
