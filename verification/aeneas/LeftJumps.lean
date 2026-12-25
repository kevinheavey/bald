import ElfReplaceOwn
import ScanOn
import ParseRun
import YieldLoop

/-! What a function that moves leaves behind. Each of its names either has a jump to its new place at its old address, or is reported,
so that its users are laid out again. The jumps fit in the names' room, and meet neither each other nor what the patch placed. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_own
open PartialLoop (Gives)
namespace LeftJumps
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Pin := bald_elf_replace_copies.entry.Pinned
variable {σ : Type} [Foreign σ] [Calls σ] {T : Type} (inst : core.ops.function.Fn T (Std.U64 × Pin) Bool)

/-- Two ranges of `n` bytes, at `a` and `b`, that do not meet. -/
def Apart (n a b : Std.U64) : Prop := a.val + n.val ≤ b.val ∨ b.val + n.val ≤ a.val

/-- Where offset `v` of a section at `base` is. -/
def At (base v t : Std.U64) : Prop := t.val = (base.val + v.val) % 2^64

theorem at_wrapped (base v : Std.U64) : At base v (Std.U64.wrapping_add base v) := by
  change (base.bv + v.bv).toNat = _
  rw [BitVec.toNat_add]; rfl

theorem at_checked {base v t : Std.U64} (h : base + v = ok t) : At base v t := by
  have := ParseRun.plus h
  have : t.val < 2^64 := t.bv.isLt
  unfold At; omega

/-- The name `p` leaves a jump from `j.1` to `j.2`. -/
structure Leaves (base size : Std.U64) (may : T) (taken : bald_elf_replace_spans.Taken (σ := σ)) (p : Std.U64 × Pin) (j : Std.U64 × Std.U64) :
    Prop where
  source : j.1 = p.2.address
  target : At base p.1 j.2
  room : size.val ≤ p.2.room.val
  free : bald_elf_replace_spans.Taken.meets taken j.1 size = ok false
  allowed : inst.call may p = ok true

theorem apart_ok (a size v : Std.U64) (q : Std.U64 × Pin) :
    ∃ b, jumps.closure.Insts.CoreOpsFunctionFnTupleShared5PairU64PinnedBool.call inst (a,size,v) q = ok b ∧
      (b = true → Apart size q.2.address a ∨ q.2.address = a ∧ q.1 = v) := by
  obtain ⟨w,q⟩ := q
  unfold jumps.closure.Insts.CoreOpsFunctionFnTupleShared5PairU64PinnedBool.call
  show ∃ b, (if q.address < a then _ else _) = ok b ∧ _
  by_cases lt : q.address < a
  · rw [ite_eq_left lt]
    have : q.address.val < a.val := lt
    obtain ⟨z,run,wrap,val⟩ := Straight.minus64 a q.address (by omega)
    refine ⟨decide (z ≥ size),by simp only [run,wrap,lift,bind_ok],fun h => .inl (.inl ?_)⟩
    have : size.val ≤ z.val := of_decide_eq_true h
    change q.address.val + size.val ≤ a.val; omega
  · rw [ite_eq_right lt]
    have : ¬ q.address.val < a.val := lt
    obtain ⟨z,run,wrap,val⟩ := Straight.minus64 q.address a (by omega)
    simp only [run,wrap,lift,bind_ok]
    by_cases far : z ≥ size
    · have : size.val ≤ z.val := far
      exact ⟨true,by rw [ite_eq_left far],fun _ => .inl (.inr (by omega))⟩
    · rw [ite_eq_right far]
      by_cases here : q.address = a
      · exact ⟨decide (w = v),by rw [ite_eq_left here],fun h => .inr ⟨here,of_decide_eq_true h⟩⟩
      · exact ⟨false,by rw [ite_eq_right here],by simp⟩

/-- **What a moved function leaves.** -/
theorem jumps_known (pins : Slice (Std.U64 × Pin)) (base size : Std.U64) (may : T) (taken : bald_elf_replace_spans.Taken (σ := σ))
    (js : alloc.vec.Vec (Std.U64 × Std.U64)) (left : alloc.vec.Vec Std.U64)
    (some_ : 0 < size.val) (ran : jumps inst pins (base,size) may taken = ok (js,left)) :
    (∀ p ∈ pins.val, p.1 ∈ left.val ∨ ∃ j ∈ js.val, Leaves inst base size may taken p j) ∧
    (∀ j ∈ js.val, ∃ p ∈ pins.val, Leaves inst base size may taken p j) ∧
    (js.val.Pairwise fun a b => Apart size a.1 b.1) := by
  unfold jumps at ran
  obtain ⟨xs,yields,are,place⟩ := YieldLoop.numbered_at pins
  obtain ⟨i0,h,ran⟩ := PartialLoop.bound ran
  obtain rfl : (⟨pins,0⟩ : core.slice.iter.Iter _) = i0 := ParseRun.same h
  obtain ⟨i1,h,ran⟩ := PartialLoop.bound ran
  obtain rfl : (⟨⟨pins,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate _) = i1 := ParseRun.same h
  let Inv (before : List (Std.Usize × Std.U64 × Pin)) (s : alloc.vec.Vec (Std.U64 × Std.U64) × alloc.vec.Vec Std.U64) : Prop :=
    (∀ x ∈ before, x.2.1 ∈ s.2.val ∨ ∃ j ∈ s.1.val, Leaves inst base size may taken x.2 j) ∧
    (∀ j ∈ s.1.val, ∃ x ∈ before, Leaves inst base size may taken x.2 j) ∧
    s.1.val.Pairwise fun a b => Apart size a.1 b.1
  have whole : Gives (jumps_loop inst ⟨⟨pins,0⟩,0#usize⟩ pins may taken base size (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)) (Inv xs) := by
    unfold jumps_loop
    refine YieldLoop.ordered yields (fun i s => (i,s.1,s.2)) Inv (a := (alloc.vec.Vec.new _,alloc.vec.Vec.new _)) ?_ ?_ (by simp [Inv,alloc.vec.Vec.new])
    · rintro i j ⟨n,v,p⟩ ⟨js,left⟩ before rest step split ⟨each,from_,apart⟩
      have number := place before _ rest split
      -- A name that is reported.
      have reported (left1 : alloc.vec.Vec Std.U64) (h : left1.val = left.val ++ [v]) : Inv (before ++ [(n,v,p)]) (js,left1) := by
        refine ⟨fun x hx => ?_,fun j hj => ?_,apart⟩
        · rcases List.mem_append.mp hx with hx | hx
          · exact (each x hx).imp (fun m => by simp only [h]; exact List.mem_append_left _ m) id
          · obtain rfl := List.mem_singleton.mp hx
            exact .inl (by simp [h])
        · obtain ⟨x,hx,l⟩ := from_ j hj
          exact ⟨x,List.mem_append_left _ hx,l⟩
      have report : Gives (do let left1 ← alloc.vec.Vec.push left v; ok (cont (j,js,left1))) fun r : ControlFlow _ (alloc.vec.Vec (Std.U64 × Std.U64) × alloc.vec.Vec Std.U64) =>
          ∃ left1, left1.val = left.val ++ [v] ∧ r = cont (j,js,left1) :=
        Gives.step fun left1 h => Gives.ret ⟨left1,PartialLoop.pushed _ h,rfl⟩
      refine Gives.step fun r got => ?_
      obtain rfl : (some (n,v,p),j) = r := ParseRun.same (step.symm.trans got)
      show Gives (if p.room < size then _ else _) _
      by_cases small : p.room < size
      · rw [ite_eq_left small]; refine report.imp ?_; rintro _ ⟨l,h,rfl⟩; exact ⟨(js,l),rfl,reported l h⟩
      rw [ite_eq_right small]
      simp only
      refine Gives.step fun b meets => ?_
      cases b with
      | true => simp only [ite_true]; refine report.imp ?_; rintro _ ⟨l,h,rfl⟩; exact ⟨(js,l),rfl,reported l h⟩
      | false =>
      simp only [Bool.false_eq_true,ite_false]
      refine Gives.step fun s cut => Gives.step fun i1 h => ?_
      obtain rfl : (⟨s,0⟩ : core.slice.iter.Iter _) = i1 := ParseRun.same h
      have cut : s.val = before.map (·.2) := by
        have le : n.val ≤ pins.val.length := by
          rw [← are,List.length_map,← split,number]; simp
        simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cut
        rw [ite_eq_left (by simpa using le)] at cut
        rw [← ParseRun.same cut]
        simp [← are,← split,number]
      obtain ⟨key,known⟩ : ∃ key : Std.U64 × Pin → Bool, ∀ q,
          jumps.closure.Insts.CoreOpsFunctionFnTupleShared5PairU64PinnedBool.call inst (p.address,size,v) q = ok (key q) ∧
            (key q = true → Apart size q.2.address p.address ∨ q.2.address = p.address ∧ q.1 = v) :=
        ⟨_,fun q => (apart_ok inst p.address size v q).choose_spec⟩
      obtain ⟨j1,all⟩ := ScanOn.all (jumps.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairU64PinnedBool inst) (p.address,size,v) key s
        fun q _ => (Straight.pass (known q).1 _).trans rfl
      rw [all]
      simp only [bind_ok]
      show Gives (if s.val.all key = true then _ else _) _
      cases clear : s.val.all key with
      | false => simp only [Bool.false_eq_true,ite_false]; refine report.imp ?_; rintro _ ⟨l,h,rfl⟩; exact ⟨(js,l),rfl,reported l h⟩
      | true =>
      simp only [ite_true]
      have clear (x) (hx : x ∈ before) : Apart size x.2.2.address p.address ∨ x.2.2.address = p.address ∧ x.2.1 = v :=
        (known x.2).2 (List.all_eq_true.mp clear _ (by rw [cut]; exact List.mem_map_of_mem hx))
      refine Gives.step fun b2 allowed => ?_
      cases b2 with
      | false => simp only [Bool.false_eq_true,ite_false]; refine report.imp ?_; rintro _ ⟨l,h,rfl⟩; exact ⟨(js,l),rfl,reported l h⟩
      | true =>
      simp only [ite_true]
      refine Gives.step fun i2 h => ?_
      obtain rfl : (⟨alloc.vec.Vec.deref js,0⟩ : core.slice.iter.Iter _) = i2 := ParseRun.same h
      obtain ⟨j2,any⟩ := ScanOn.any (jumps.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool inst) p.address
        (fun q => decide (q.1 = p.address)) (alloc.vec.Vec.deref js) fun q _ => rfl
      rw [any]
      simp only [bind_ok]
      show Gives (if (alloc.vec.Vec.deref js).val.any (fun q => decide (q.1 = p.address)) = true then _ else _) _
      have fits : size.val ≤ p.room.val := by have : ¬ p.room.val < size.val := small; omega
      cases twin : (alloc.vec.Vec.deref js).val.any (fun q => decide (q.1 = p.address)) with
      | true =>
        -- Another name of the same place has the jump.
        simp only [ite_true]
        refine Gives.ret ⟨(js,left),rfl,fun x hx => ?_,fun j hj => ?_,apart⟩
        · rcases List.mem_append.mp hx with hx | hx
          · exact each x hx
          · obtain rfl := List.mem_singleton.mp hx
            obtain ⟨j,hj,eq⟩ := List.any_eq_true.mp twin
            have eq := of_decide_eq_true eq
            have hj : j ∈ js.val := by simpa [alloc.vec.Vec.deref] using hj
            obtain ⟨y,hy,l⟩ := from_ j hj
            refine .inr ⟨j,hj,eq,?_,fits,l.free,allowed⟩
            rcases clear y hy with far | ⟨_,h⟩
            · rw [← l.source,eq] at far
              unfold Apart at far; omega
            · rw [← h]; exact l.target
        · obtain ⟨x,hx,l⟩ := from_ j hj
          exact ⟨x,List.mem_append_left _ hx,l⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        refine Gives.step fun t sum => Gives.step fun js1 h => ?_
        have h := PartialLoop.pushed _ h
        have here : Leaves inst base size may taken (v,p) (p.address,t) := ⟨rfl,by first | exact at_checked sum | exact ParseRun.same sum ▸ at_wrapped base v,fits,meets,allowed⟩
        refine Gives.ret ⟨(js1,left),rfl,fun x hx => ?_,fun j hj => ?_,?_⟩
        · rcases List.mem_append.mp hx with hx | hx
          · exact (each x hx).imp id fun ⟨j,hj,l⟩ => ⟨j,by simp only [h]; exact List.mem_append_left _ hj,l⟩
          · obtain rfl := List.mem_singleton.mp hx
            exact .inr ⟨_,by simp [h],here⟩
        · simp only [h] at hj
          rcases List.mem_append.mp hj with hj | hj
          · obtain ⟨x,hx,l⟩ := from_ j hj
            exact ⟨x,List.mem_append_left _ hx,l⟩
          · obtain rfl := List.mem_singleton.mp hj
            exact ⟨(n,v,p),by simp,here⟩
        · simp only [h]
          refine List.pairwise_append.mpr ⟨apart,by simp,fun a ha b hb => ?_⟩
          obtain rfl := List.mem_singleton.mp hb
          obtain ⟨y,hy,l⟩ := from_ a ha
          rcases clear y hy with far | ⟨eq,_⟩
          · rw [← l.source] at far; exact far
          · have := List.any_eq_false.mp twin a (by simpa [alloc.vec.Vec.deref] using ha)
            exact absurd (l.source.trans eq) (by simpa using this)
    · rintro i j ⟨js,left⟩ step here
      refine Gives.step fun r got => ?_
      obtain rfl : (none,j) = r := ParseRun.same (step.symm.trans got)
      exact Gives.ret here
  obtain ⟨each,from_,apart⟩ := whole _ ran
  have mem (p) : p ∈ pins.val ↔ ∃ x ∈ xs, x.2 = p := by rw [← are]; exact List.mem_map
  refine ⟨fun p hp => ?_,fun j hj => ?_,apart⟩
  · obtain ⟨x,hx,rfl⟩ := (mem p).mp hp
    exact each x hx
  · obtain ⟨x,hx,l⟩ := from_ j hj
    exact ⟨x.2,(mem _).mpr ⟨x,hx,rfl⟩,l⟩

#print axioms jumps_known

end LeftJumps
