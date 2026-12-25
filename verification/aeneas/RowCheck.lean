import ReaderRows
import CrelWords

/-! The check that the rows of a table stay inside their section, and use symbols that exist. It returns, and it reports only a row
that breaks one of the two rules, whatever maxima the walk over the table gave. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr Rela)
open bald_input_relocations bald_reloc_records
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false in
/-- As `expands` in CrelCompact, for this crate's translation. -/
theorem compact_row_returns {c : CompactRela} : Returns (CompactRela.decode c) := by
  unfold CompactRela.decode
  have k : KIND_BITS.val < 32 := by simp [KIND_BITS]
  obtain ⟨w,sub,sub',_⟩ := Straight.minus32 ⟨(1#u32 : Std.U32).bv <<< KIND_BITS.val⟩ 1#u32 (by simp [KIND_BITS]; decide)
  have wrap : Std.U32.wrapping_shl 1#u32 KIND_BITS = ⟨(1#u32 : Std.U32).bv <<< KIND_BITS.val⟩ :=
    (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (1#u32 : Std.U32).bv.shiftLeft (Nat.mod_eq_of_lt k))
  have one : (1#u32 : Std.U32) <<< KIND_BITS = ok ⟨(1#u32 : Std.U32).bv <<< KIND_BITS.val⟩ := Straight.shlBy _ _ k
  have down : c.info >>> KIND_BITS = ok ⟨c.info.bv >>> KIND_BITS.val⟩ := Straight.shrBy _ _ k
  have up (x : Std.U64) : x <<< 32#i32 = ok ⟨x.bv <<< 32⟩ := Straight.shl x 32#i32 (by decide)
  simp only [lift,one,wrap,down,up,sub,sub',Std.bind_ok]
  exact ⟨_,rfl⟩

/-- How many rows are left. -/
def ahead : iter.Iter → Nat
  | .Full i => i.slice.val.length - i.i
  | .Compact i => i.slice.val.length - i.i

/-- The rows that the iterator still has. -/
def Holds : iter.Iter → Rela → Prop
  | .Full i,x => ∃ j, i.i ≤ j ∧ i.slice.val[j]? = some x
  | .Compact i,x => ∃ j, i.i ≤ j ∧ ∃ c, i.slice.val[j]? = some c ∧ CompactRela.decode c = ok x

theorem row_next {i : iter.Iter} : Yields (iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next i) fun r =>
    (r.1 = none ∨ ahead r.2 < ahead i) ∧ (∀ x, r.1 = some x → Holds i x) ∧ (r.1 ≠ none → ∀ y, Holds r.2 y → Holds i y) := by
  unfold iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next
  cases i with
  | Full i =>
    dsimp only
    refine Yields.step iter_returns fun r run => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok run
    · refine Yields.step ⟨none,rfl⟩ fun _ run => ?_
      cases same run
      exact Yields.value ⟨.inl rfl,nofun,fun no => (no rfl).elim⟩
    · refine Yields.step ⟨some x,rfl⟩ fun _ run => ?_
      cases same run
      refine Yields.value ⟨.inr ?_,fun y is => by cases is; exact ⟨i.i,Nat.le_refl _,here⟩,fun _ y ⟨j,le,at_⟩ => ⟨j,by dsimp only at le; omega,at_⟩⟩
      have := (List.getElem?_eq_some_iff.mp here).1
      simp only [ahead]; omega
  | Compact i =>
    dsimp only
    refine Yields.step iter_returns fun r run => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok run
    · refine Yields.step ⟨none,rfl⟩ fun _ run => ?_
      cases same run
      exact Yields.value ⟨.inl rfl,nofun,fun no => (no rfl).elim⟩
    · obtain ⟨y,full⟩ := compact_row_returns (c := x)
      refine Yields.next (Q := fun o => o = some y) ?_ fun _ _ is => ?_
      · simp only [core.option.Option.map]
        refine Yields.step ⟨y,full⟩ fun z again => ?_
        cases same (full.symm.trans again)
        exact Yields.value rfl
      subst is
      refine Yields.value ⟨.inr ?_,fun y is => by cases is; exact ⟨i.i,Nat.le_refl _,x,here,full⟩,fun _ y ⟨j,le,at_⟩ => ⟨j,by dsimp only at le; omega,at_⟩⟩
      have := (List.getElem?_eq_some_iff.mp here).1
      simp only [ahead]; omega

/-- A search over the rows returns if the test does. -/
theorem rows_find_returns {P : Type} {pred : core.ops.function.FnMut P Rela Bool} (h : ∀ p x, Returns (pred.call_mut p x)) {i p} :
    Returns (core.iter.traits.iterator.Iterator.find.default iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela pred i p) := by
  unfold core.iter.traits.iterator.Iterator.find.default
  refine looped (fun _ => True) (fun a => ahead a.1) ?_ ?_ _ trivial
  · rintro ⟨it,p⟩ _
    refine ParseReturns.step (row_next (i := it)).returns fun r _ => ?_
    obtain ⟨o,it'⟩ := r
    cases o with
    | none => exact ParseReturns.value
    | some x =>
      refine ParseReturns.step (h p x) fun r _ => ?_
      obtain ⟨b,q⟩ := r
      show Returns (if b = true then _ else _)
      split <;> exact ParseReturns.value
  · rintro ⟨it,p⟩ y _ run
    refine ⟨trivial,?_⟩
    dsimp only at run
    peel run with r step
    obtain ⟨_,again,less⟩ := row_next (i := it)
    cases same (again.symm.trans step)
    obtain ⟨o,it'⟩ := r
    cases o with
    | none => cases same run
    | some x =>
      peel run with r call
      obtain ⟨b,q⟩ := r
      obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
      · cases same run
      · cases same run
        exact less.1.resolve_left nofun

/-- What the search finds is one of the rows, and passes a test whose state never changes. -/
theorem rows_find_ok {P : Type} {pred : core.ops.function.FnMut P Rela Bool} {p : P} (still : ∀ x b q, pred.call_mut p x = ok (b,q) → q = p) {i r}
    (h : core.iter.traits.iterator.Iterator.find.default iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela pred i p = ok r) :
    ∀ x, r.1 = some x → Holds i x ∧ pred.call_mut p x = ok (true,p) := by
  unfold core.iter.traits.iterator.Iterator.find.default at h
  refine loop_ok (fun a => a.2 = p ∧ ∀ y, Holds a.1 y → Holds i y) (fun a => ahead a.1)
    (fun r => ∀ x, r.1 = some x → Holds i x ∧ pred.call_mut p x = ok (true,p)) ?_ ?_ _ _ ⟨rfl,fun _ h => h⟩ h
  · rintro ⟨it,q⟩ y ⟨is,kept⟩ run
    dsimp only at is kept run
    subst is
    peel run with r step
    obtain ⟨_,again,less,_,more⟩ := row_next (i := it)
    cases same (again.symm.trans step)
    obtain ⟨o,it'⟩ := r
    cases o with
    | none => cases same run
    | some x =>
      peel run with r call
      obtain ⟨b,q'⟩ := r
      obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
      · cases same run
      · cases same run
        exact ⟨⟨still _ _ _ call,fun y h => kept y (more nofun y h)⟩,less.resolve_left nofun⟩
  · rintro ⟨it,q⟩ y ⟨is,kept⟩ run
    dsimp only at is kept run
    subst is
    peel run with r step
    obtain ⟨_,again,_,one,more⟩ := row_next (i := it)
    cases same (again.symm.trans step)
    obtain ⟨o,it'⟩ := r
    cases o with
    | none => cases same run; exact nofun
    | some x =>
      peel run with r call
      obtain ⟨b,q'⟩ := r
      obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
      · cases same run
        intro z is
        cases is
        have := still _ _ _ call
        subst this
        exact ⟨kept x (one x rfl),by rw [call,yes]⟩
      · cases same run

theorem rows_iter_returns {r : Relocations} : Returns (Relocations.iter r) := by
  unfold Relocations.iter
  cases r <;> exact ParseReturns.step ⟨_,rfl⟩ fun _ _ => ParseReturns.value

attribute [returns ↓] rows_iter_returns

/-- One of the rows uses a symbol that the object does not have, or lies behind the section. -/
def Astray (symbols : Nat) (known : Bool) (size : Nat) (rows : Relocations) : Prop :=
  ∃ l, Listed rows l ∧ ∃ x ∈ l, (known = false ∧ symbols ≤ x.r_info.val / 2^32) ∨ size < x.r_offset.val

/-- Each compact row stands for a full one. -/
theorem listed_all (rows : Relocations) : ∃ l, Listed rows l := by
  cases rows with
  | Full s => exact ⟨s.val,rfl⟩
  | Compact s =>
    show ∃ l, List.Forall₂ (fun c x => CompactRela.decode c = ok x) s.val l
    generalize s.val = cs
    induction cs with
    | nil => exact ⟨[],.nil⟩
    | cons c cs ih =>
      obtain ⟨l,rest⟩ := ih
      obtain ⟨x,one⟩ := compact_row_returns (c := c)
      exact ⟨x::l,.cons one rest⟩

theorem listed_holds {rows : Relocations} {l i x} (listed : Listed rows l) (start : Relocations.iter rows = ok i) (h : Holds i x) : x ∈ l := by
  unfold Relocations.iter at start
  cases rows with
  | Full s =>
    peel start with it first
    cases same first
    cases same start
    obtain ⟨j,_,here⟩ := h
    rw [show l = s.val from listed]
    exact List.mem_of_getElem? here
  | Compact s =>
    peel start with it first
    cases same first
    cases same start
    obtain ⟨j,_,c,here,full⟩ := h
    have listed : List.Forall₂ (fun c x => CompactRela.decode c = ok x) s.val l := listed
    rw [List.forall₂_iff_get] at listed
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    have one := listed.2 j lt (by rw [← listed.1]; exact lt)
    simp only [List.get_eq_getElem] at one
    dsimp only at is
    rw [is,full] at one
    cases same one
    exact List.getElem_mem _

theorem check_allocated_yields {nm n rows known} {size : Std.U64} {most} : Yields (bounds.check_allocated nm n rows known size most) fun r =>
    ∀ e, r = .Err e → Astray n.val known size.val rows := by
  have test (c x) : Yields (bounds.check_allocated.closure.Insts.CoreOpsFunctionFnMutTupleShared5RelaBool.call_mut c x) fun r =>
      r.2 = c ∧ (r.1 = true → (c.1 = false ∧ c.2.1.val ≤ x.r_info.val / 2^32) ∨ c.2.2.val < x.r_offset.val) := by
    unfold bounds.check_allocated.closure.Insts.CoreOpsFunctionFnMutTupleShared5RelaBool.call_mut
    obtain ⟨b,i,i1⟩ := c
    dsimp only
    refine Yields.either (fun _ => Yields.value ⟨rfl,fun yes => .inr (by simpa using yes)⟩) fun no => ?_
    refine Yields.next sym_yields fun s _ is => ?_
    refine Yields.either (fun yes => Yields.value ⟨rfl,fun _ => .inl ⟨by simpa using no,by have : i.val ≤ s.val := yes; omega⟩⟩) fun _ => ?_
    exact Yields.value ⟨rfl,fun yes => .inr (by simpa using yes)⟩
  obtain ⟨i,start,r,run,stray⟩ : ∃ i, Relocations.iter rows = ok i ∧ ∃ r, core.iter.traits.iterator.Iterator.find.default
      iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela bounds.check_allocated.closure.Insts.CoreOpsFunctionFnMutTupleShared5RelaBool i (known,n,size) = ok r ∧
      ∀ x, r.1 = some x → Astray n.val known size.val rows := by
    obtain ⟨i,start⟩ := rows_iter_returns (r := rows)
    obtain ⟨r,run⟩ := rows_find_returns (pred := bounds.check_allocated.closure.Insts.CoreOpsFunctionFnMutTupleShared5RelaBool)
      (fun p x => (test p x).returns) (i := i) (p := (known,n,size))
    refine ⟨i,start,r,run,fun x is => ?_⟩
    have found := rows_find_ok (fun x b q call => by
      obtain ⟨_,again,is,_⟩ := test (known,n,size) x
      cases same (again.symm.trans call)
      exact is) run x is
    obtain ⟨l,listed⟩ := listed_all rows
    obtain ⟨_,again,_,bad⟩ := test (known,n,size) x
    cases same (again.symm.trans found.2)
    exact ⟨l,listed,x,listed_holds listed start found.1,bad rfl⟩
  obtain ⟨o,c⟩ := r
  unfold bounds.check_allocated
  dsimp only
  repeat' refine Yields.either (fun _ => ?_) fun _ => ?_
  all_goals first
    | exact Yields.value nofun
    | (refine Yields.step ⟨i,start⟩ fun _ again => ?_
       cases same (start.symm.trans again)
       refine Yields.step ⟨_,run⟩ fun _ again => ?_
       cases same (run.symm.trans again)
       dsimp only [Std.uncurry]
       cases o with
       | none => exact Yields.value nofun
       | some x => yields <;> exact fun _ _ => stray x rfl)

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The check of one table: the walk returns, and the check reports only a bad row. -/
theorem walked_yields {T : Type} {inst : core.ops.function.FnMut T Rela Unit} {rows v} (maxima : Returns (bounds.maxima (σ := σ) inst rows v)) :
    Yields (bounds.Walked.scan (σ := σ) inst rows v) fun w => ∀ nm n known (size : Std.U64), Yields (bounds.Walked.check w nm n known size) fun r =>
      ∀ e, r = .Err e → Astray n.val known size.val rows := by
  unfold bounds.Walked.scan
  exact Yields.step maxima fun m _ => Yields.value fun nm n known size => check_allocated_yields

theorem unit_returns {T I : Type} {f : T → I → Result T} (h : ∀ c x, Returns (f c x)) (c x) : Returns (core.ops.function.FnMut.restoreUnit f c x) := by
  unfold core.ops.function.FnMut.restoreUnit
  exact step (h c x) fun _ _ => ParseReturns.value

theorem visit_table (c x) : Returns (check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple.call_mut c x) := by
  unfold check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple.call_mut
  through

theorem visit_one (c x) : Returns (check_one.closure.Insts.CoreOpsFunctionFnMutTupleRelaTuple.call_mut c x) := by
  unfold check_one.closure.Insts.CoreOpsFunctionFnMutTupleRelaTuple.call_mut
  through

/-- An error of the check of a table names a bad row. -/
theorem walked [Quiet σ] {rows w nm n known} {size : Std.U64} {e}
    (scan : bounds.Walked.scan (σ := σ) check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple rows () = ok w)
    (check : bounds.Walked.check w nm n known size = ok (.Err e)) : Astray n.val known size.val rows := by
  obtain ⟨_,again,tells⟩ := walked_yields (σ := σ) (rows := rows) (v := ())
    (Quiet.maxima check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple rows () fun c x => by unfold check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple; exact unit_returns visit_table c x)
  cases same (again.symm.trans scan)
  obtain ⟨_,again,tells⟩ := tells nm n known size
  cases same (again.symm.trans check)
  exact tells _ rfl

@[returns ↓] theorem maxima_returns [Quiet σ] {rows} : Returns (bounds.Walked.scan (σ := σ) check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple rows ()) :=
  (walked_yields (Quiet.maxima _ rows () fun c x => by unfold check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple; exact unit_returns visit_table c x)).returns

@[returns ↓] theorem table_check_returns {w nm n known size} : Returns (bounds.Walked.check w nm n known size) := check_allocated_yields.returns

/-- The check of the tables that were left for later reports a bad row of one of them. -/
theorem deferred_yields [Quiet σ] {par nm n} {l : Slice (Relocations × Bool × Std.U64)} : Yields (check_deferred (σ := σ) par nm n l) fun r =>
    ∀ e, r = .Err e → ∃ z ∈ l.val, Astray n.val z.2.1 z.2.2.val z.1 := by
  unfold check_deferred
  obtain ⟨o,run,inside⟩ := Quiet.first_bad (σ := σ) par nm n l
  refine Yields.step ⟨o,run⟩ fun o' again => ?_
  cases same (run.symm.trans again)
  cases o with
  | none => exact Yields.value nofun
  | some i =>
  have inside := inside i rfl
  refine Yields.step (slot_there inside) fun z at_ => ?_
  have mem : z ∈ l.val := List.mem_of_getElem? (at_ok at_)
  obtain ⟨rows,known,size⟩ := z
  unfold check_one
  dsimp only [Std.uncurry]
  refine Yields.next (walked_yields (Quiet.maxima _ rows () fun c x => by unfold check_one.closure.Insts.CoreOpsFunctionFnMutTupleRelaTuple; exact unit_returns visit_one c x)) fun w _ tells => ?_
  obtain ⟨r,check,bad⟩ := tells nm n known size
  exact ⟨r,check,fun e is => ⟨_,mem,bad e is⟩⟩

@[returns ↓] theorem deferred_returns [Quiet σ] {par nm n l} : Returns (check_deferred (σ := σ) par nm n l) := deferred_yields.returns

#print axioms check_allocated_yields
#print axioms deferred_yields

end bald_input_parse
