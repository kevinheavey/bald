import UndefinedCandidates

/-! When the two real candidate walks finish without pushing a name. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverPositiveDiag
open bald_undefined_collect.candidates
open bald_resolve_types (Global)
open bald_input_types (GlobalId)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A defined name may have strong references. For an undefined weak name
the zero strong-reference encoding also rules out forced references. -/
def Quiet (g : Global (σ := σ)) : Prop :=
  g.rank = 0#u8 → g.def = .WeakUndef → g.strong = 0#u32

/-- An executable test on the resolution, independent of candidate traversal. -/
def quiet (g : Global (σ := σ)) : Bool :=
  g.rank != 0#u8 || (match g.def with | .WeakUndef => g.strong == 0#u32 | _ => true)

omit [Calls σ] in
theorem quiet_iff (g : Global (σ := σ)) : quiet g = true ↔ Quiet g := by
  unfold quiet Quiet
  by_cases h : g.rank = 0#u8
  · cases g.def <;> simp [h]
  · simp [h]

variable {rules : CandidateRules} {globals : Slice (Global (σ := σ))} {markers : Slice GlobalId}

theorem skipName (imports : rules.reports_imports = false) (versions : rules.versions_bind = false)
    {g : Global (σ := σ)} (clear : Quiet g) : needs_definition g rules = ok false := by
  by_cases rank : g.rank = 0#u8
  · simp only [needs_definition,bald_resolve_types.RANK_UNDEF,rank,bne_self_eq_false,
      Bool.false_eq_true,ite_false]
    cases h : g.def <;> simp only [bind_ok,ite_true,Bool.false_eq_true,ite_false]
    · have strong := clear rank h
      have no : Global.strong_ref g = ok none := by
        unfold Global.strong_ref
        rw [strong]
        rfl
      simp [no,versions,bald_resolve_types.LostCopy.Insts.CoreCmpPartialEqLostCopy.eq]
    · simp [bald_resolve_types.DynamicSource.Insts.CoreCmpPartialEqDynamicSource.eq,imports]
      split <;> simp
  · simp [needs_definition,bald_resolve_types.RANK_UNDEF,rank]

private theorem skipOne (imports : rules.reports_imports = false) (versions : rules.versions_bind = false)
    (all : ∀ g ∈ globals.val, Quiet g) {i : Std.Usize} (inside : i.val < globals.val.length) (v) :
    add_candidate globals markers rules i v = ok v := by
  have atIndex : globals.val[i.val]? = some globals.val[i.val] := List.getElem?_eq_getElem inside
  have read : Slice.index_usize globals i = ok globals.val[i.val] := by simp [Slice.index_usize,atIndex]
  simp only [add_candidate,read,bind_ok,skipName imports versions (all _ (List.getElem_mem inside)),
    Bool.false_eq_true,ite_false]

private theorem listed (imports : rules.reports_imports = false) (versions : rules.versions_bind = false)
    (all : ∀ g ∈ globals.val, Quiet g) (ids : Slice GlobalId)
    (valid : ∀ id ∈ ids.val, (show Std.U32 from id).val < globals.val.length)
    (xs : List GlobalId) (i : Nat) (rest : ids.val.drop i = xs) (v) :
    undefined_candidates_loop0 ⟨ids,i⟩ globals markers rules v = ok v := by
  induction xs generalizing i with
  | nil =>
    rw [undefined_candidates_loop0]
    exact LoopRounds.last (by simp [undefined_candidates_loop0.body,LoopRounds.noItem _ i rest])
  | cons x xs ih =>
    obtain ⟨next,rest',mem⟩ := LoopRounds.item ids i x xs rest
    have inside : (UScalar.cast .Usize x).val < globals.val.length := by simpa using valid x mem
    rw [undefined_candidates_loop0,LoopRounds.more (y := (⟨ids,i+1⟩,v))
      (by simp [undefined_candidates_loop0.body,next,GlobalId.index,skipOne imports versions all inside])]
    exact ih (i+1) rest'

private theorem suffix (imports : rules.reports_imports = false) (versions : rules.versions_bind = false)
    (all : ∀ g ∈ globals.val, Quiet g) (n : Nat) {a b : Std.Usize}
    (high : b.val = globals.val.length) (left : b.val - a.val = n) (v) :
    undefined_candidates_loop1 ⟨a,b⟩ globals markers rules v = ok v := by
  induction n generalizing a with
  | zero =>
    rw [undefined_candidates_loop1]
    have done_ := LoopRounds.noNumber a b (by omega)
    exact LoopRounds.last (by simp [undefined_candidates_loop1.body,done_])
  | succ n ih =>
    obtain ⟨j,val,next⟩ := LoopRounds.number a b (by omega)
    have inside : a.val < globals.val.length := by omega
    rw [undefined_candidates_loop1,LoopRounds.more (y := (⟨j,b⟩,v))
      (by simp [undefined_candidates_loop1.body,next,skipOne imports versions all inside])]
    exact ih (a := j) (by omega)

/-- The explicit list may include duplicates and stale entries. The tail may
overlap it. Neither traversal has to allocate or cast a candidate index. -/
theorem noCandidates (imports : rules.reports_imports = false) (versions : rules.versions_bind = false)
    (all : ∀ g ∈ globals.val, Quiet g) {ids : Slice GlobalId}
    (valid : ∀ id ∈ ids.val, (show Std.U32 from id).val < globals.val.length) (tail : Std.Usize) :
    undefined_candidates globals (ids,tail) markers rules = ok (alloc.vec.Vec.new _) := by
  unfold undefined_candidates
  have start := listed (markers := markers) imports versions all ids valid ids.val 0 rfl (alloc.vec.Vec.new _)
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  change (undefined_candidates_loop0 ⟨ids,0⟩ globals markers rules (alloc.vec.Vec.new _) >>= fun w =>
    undefined_candidates_loop1 ⟨tail,globals.len⟩ globals markers rules w) = _
  rw [start]
  exact (bind_ok _ _).trans (suffix imports versions all _ (by simp) rfl _)

#print axioms quiet_iff
#print axioms skipName
#print axioms noCandidates
end bald_undefined_diagnose.DriverPositiveDiag
