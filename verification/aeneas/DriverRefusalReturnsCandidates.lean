import DriverPositiveDiagCandidates

/-! Normal return and a push bound for both candidate walks in a static GNU link.
The explicit worklist may repeat indices or overlap the tail. -/
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open bald_undefined_collect.candidates
open bald_resolve_types (Global StrongReference)
open bald_input_types (GlobalId)

namespace LinkReference.Equivalence.DriverRefusalReturns
variable {σ : Type} [Foreign σ]

private abbrev Entry := GlobalId × Option StrongReference × Std.U8
private abbrev fixed : CandidateRules := ⟨false,false,false,false⟩

private theorem normal {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

private theorem strongReturns (g : Global (σ := σ)) : ∃ o, Global.strong_ref g = ok o := by
  unfold Global.strong_ref
  split
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · rename_i h0 h1 h2
    have bound : StrongReference.FILE_BASE.val ≤ g.strong.val := by
      have hn : g.strong.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      have hf : g.strong.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
      have he : g.strong.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq h)
      simp [StrongReference.FILE_BASE]
      omega
    obtain ⟨i,sub,_⟩ := normal (UScalar.sub_spec (x := g.strong) (y := StrongReference.FILE_BASE) bound)
    have lifted : ∀ x : Std.U32, lift x = ok x := fun _ => rfl
    simp only [*,bind_ok,bald_input_types.FileId.from_u32]
    exact ⟨_,rfl⟩

variable [Calls σ]

private theorem needsReturns (g : Global (σ := σ)) : ∃ b, needs_definition g fixed = ok b := by
  by_cases h : DriverPositiveDiag.Quiet g
  · exact ⟨_,DriverPositiveDiag.skipName (rules := fixed) rfl rfl h⟩
  · unfold DriverPositiveDiag.Quiet at h
    push Not at h
    obtain ⟨rank,weak,strong⟩ := h
    obtain ⟨o,call⟩ := strongReturns g
    have yes := (strong_exact call).mpr strong
    refine ⟨true,?_⟩
    simp [needs_definition,bald_resolve_types.RANK_UNDEF,rank,weak,call,yes,
      bald_resolve_types.LostCopy.Insts.CoreCmpPartialEqLostCopy.eq]

variable {globals : Slice (Global (σ := σ))} {markers : Slice GlobalId}

private theorem addReturns (few : globals.val.length < 2^32) {i : Std.Usize}
    (inside : i.val < globals.val.length) (v : alloc.vec.Vec Entry) (room : v.val.length < Std.Usize.max) :
    ∃ w, add_candidate globals markers fixed i v = ok w ∧ w.val.length ≤ v.val.length + 1 := by
  have atIndex : globals.val[i.val]? = some globals.val[i.val] := List.getElem?_eq_getElem inside
  have read : Slice.index_usize globals i = ok globals.val[i.val] := by simp [Slice.index_usize,atIndex]
  obtain ⟨b,test⟩ := needsReturns globals.val[i.val]
  cases b
  · exact ⟨v,by simp [add_candidate,read,test],by omega⟩
  · have fits : i ≤ UScalar.cast .Usize core.num.U32.MAX := by
      simp [U32.rMax]
      omega
    have num : GlobalId.from_usize_unchecked i = ok (UScalar.cast .U32 i) := by
      have check := Straight.holds _ fits
      clear fits
      simp only [GlobalId.from_usize_unchecked,lift,bind_ok, *]
    obtain ⟨o,call⟩ := strongReturns globals.val[i.val]
    obtain ⟨w,push,eq⟩ := normal (alloc.vec.Vec.push_spec v (UScalar.cast .U32 i,o,globals.val[i.val].visibility) room)
    refine ⟨w,?_,by simp [eq]⟩
    simp only [add_candidate,read,test,bind_ok,ite_true,num,call,push]
    rfl

theorem candidateRange {gs : List (Global (σ := σ))} {rules : CandidateRules} {is cs}
    (picked : Picked gs rules is cs) : ∀ c ∈ cs, (show Std.U32 from c.1).val < gs.length := by
  induction picked with
  | nil => simp
  | skip _ _ _ hyp => exact hyp
  | pick here _ _ eq _ hyp =>
    intro c mem
    rcases List.mem_cons.mp mem with rfl|mem
    · simp only [eq]
      exact (List.getElem?_eq_some_iff.mp here).1
    exact hyp c mem

private theorem listed (few : globals.val.length < 2^32) (ids : Slice GlobalId)
    (valid : ∀ id ∈ ids.val, (show Std.U32 from id).val < globals.val.length)
    (xs : List GlobalId) (i : Nat) (rest : ids.val.drop i = xs) (v : alloc.vec.Vec Entry)
    (room : v.val.length + xs.length ≤ Std.Usize.max) :
    ∃ w, undefined_candidates_loop0 ⟨ids,i⟩ globals markers fixed v = ok w ∧
      w.val.length ≤ v.val.length + xs.length := by
  induction xs generalizing i v with
  | nil =>
    refine ⟨v,?_,by simp⟩
    rw [undefined_candidates_loop0]
    exact LoopRounds.last (by simp [undefined_candidates_loop0.body,LoopRounds.noItem _ i rest])
  | cons x xs ih =>
    obtain ⟨next,rest',mem⟩ := LoopRounds.item ids i x xs rest
    have inside : (UScalar.cast .Usize x).val < globals.val.length := by simpa using valid x mem
    rw [List.length_cons] at room
    obtain ⟨v',run,bound⟩ := addReturns (markers := markers) few inside v (by omega)
    obtain ⟨w,done_,size⟩ := ih (i+1) rest' v' (by omega)
    refine ⟨w,?_,by rw [List.length_cons]; omega⟩
    rw [undefined_candidates_loop0,LoopRounds.more (y := (⟨ids,i+1⟩,v'))
      (by simp [undefined_candidates_loop0.body,next,GlobalId.index,run])]
    exact done_

private theorem suffix (few : globals.val.length < 2^32) (n : Nat) {a b : Std.Usize}
    (high : b.val = globals.val.length) (left : b.val - a.val = n) (v : alloc.vec.Vec Entry)
    (room : v.val.length + n ≤ Std.Usize.max) :
    ∃ w, undefined_candidates_loop1 ⟨a,b⟩ globals markers fixed v = ok w ∧
      w.val.length ≤ v.val.length + n := by
  induction n generalizing a v with
  | zero =>
    refine ⟨v,?_,by simp⟩
    rw [undefined_candidates_loop1]
    have done_ := LoopRounds.noNumber a b (by omega)
    exact LoopRounds.last (by simp [undefined_candidates_loop1.body,done_])
  | succ n ih =>
    obtain ⟨j,val,next⟩ := LoopRounds.number a b (by omega)
    have inside : a.val < globals.val.length := by omega
    obtain ⟨v',run,bound⟩ := addReturns (markers := markers) few inside v (by omega)
    obtain ⟨w,done_,size⟩ := ih (a := j) (by omega) v' (by omega)
    refine ⟨w,?_,by omega⟩
    rw [undefined_candidates_loop1,LoopRounds.more (y := (⟨j,b⟩,v'))
      (by simp [undefined_candidates_loop1.body,next,run])]
    exact done_

theorem candidatesReturn {ids : Slice GlobalId} (tail : Std.Usize)
    (few : globals.val.length < 2^32)
    (valid : ∀ id ∈ ids.val, (show Std.U32 from id).val < globals.val.length)
    (room : ids.val.length + (globals.val.length - tail.val) ≤ Std.Usize.max) :
    ∃ cs, undefined_candidates globals (ids,tail) markers ⟨false,false,false,false⟩ = ok cs ∧
      cs.val.length ≤ ids.val.length + (globals.val.length - tail.val) := by
  obtain ⟨v,start,bound⟩ := listed (markers := markers) few ids valid ids.val 0 rfl (alloc.vec.Vec.new _)
    (by simp)
  simp at bound
  obtain ⟨cs,finish,size⟩ := suffix (markers := markers) few (globals.val.length - tail.val)
    (a := tail) (b := globals.len) (by simp) (by simp) v (by omega)
  refine ⟨cs,?_,by omega⟩
  unfold undefined_candidates
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  change (undefined_candidates_loop0 ⟨ids,0⟩ globals markers fixed (alloc.vec.Vec.new _) >>= fun w =>
    undefined_candidates_loop1 ⟨tail,globals.len⟩ globals markers fixed w) = _
  rw [start]
  exact (bind_ok _ _).trans finish

#print axioms candidatesReturn
#print axioms candidateRange
end LinkReference.Equivalence.DriverRefusalReturns
