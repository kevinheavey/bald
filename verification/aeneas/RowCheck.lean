import ReaderRows
import CrelWords
import ReturnsSmall

/-! The check that the rows of a table stay inside their section, and use symbols that exist. It returns, and it reports only a row
that breaks one of the two rules. If it reports none, every row keeps both. -/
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

/-- A row is the next one or comes later. -/
theorem row_covers {i : iter.Iter} {r} (run : iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next i = ok r) :
    ∀ y, Holds i y → r.1 = some y ∨ r.1 ≠ none ∧ Holds r.2 y := by
  unfold iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next at run
  cases i with
  | Full i =>
    dsimp only at run
    peel run with p step
    obtain ⟨o,it'⟩ := p
    peel run with o' again
    cases same run
    intro y ⟨j,le,at_⟩
    obtain ⟨rfl,over_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok step
    · have := (List.getElem?_eq_some_iff.mp at_).1
      omega
    · cases same again
      by_cases e : i.i = j
      · subst e; exact .inl (by rw [← here,← at_])
      · exact .inr ⟨nofun,j,by dsimp only; omega,at_⟩
  | Compact i =>
    dsimp only at run
    peel run with p step
    obtain ⟨o,it'⟩ := p
    peel run with o' again
    cases same run
    intro y ⟨j,le,c,at_,full⟩
    obtain ⟨rfl,over_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok step
    · have := (List.getElem?_eq_some_iff.mp at_).1
      omega
    · simp only [core.option.Option.map] at again
      peel again with z one
      cases same again
      by_cases e : i.i = j
      · subst e
        cases here.symm.trans at_
        exact .inl (by rw [same (one.symm.trans full)])
      · exact .inr ⟨nofun,j,by dsimp only; omega,c,at_,full⟩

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

/-- If the search finds nothing, every row fails the test. -/
theorem rows_find_none {P : Type} {pred : core.ops.function.FnMut P Rela Bool} {p : P} (still : ∀ x b q, pred.call_mut p x = ok (b,q) → q = p) {i r}
    (h : core.iter.traits.iterator.Iterator.find.default iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela pred i p = ok r) :
    r.1 = none → ∀ x, Holds i x → pred.call_mut p x = ok (false,p) := by
  unfold core.iter.traits.iterator.Iterator.find.default at h
  refine loop_ok (fun a => a.2 = p ∧ ∀ y, Holds i y → Holds a.1 y ∨ pred.call_mut p y = ok (false,p)) (fun a => ahead a.1)
    (fun r => r.1 = none → ∀ x, Holds i x → pred.call_mut p x = ok (false,p)) ?_ ?_ _ _ ⟨rfl,fun _ h => .inl h⟩ h
  · rintro ⟨it,q⟩ y ⟨is,kept⟩ run
    dsimp only at is kept run
    subst is
    peel run with r step
    obtain ⟨_,again,less,_,_⟩ := row_next (i := it)
    cases same (again.symm.trans step)
    have covers := row_covers step
    obtain ⟨o,it'⟩ := r
    cases o with
    | none => cases same run
    | some x =>
      peel run with r call
      obtain ⟨b,q'⟩ := r
      obtain ⟨_,run⟩ | ⟨no,run⟩ := tested run
      · cases same run
      · cases same run
        have := still _ _ _ call
        subst this
        refine ⟨⟨rfl,fun y had => ?_⟩,less.resolve_left nofun⟩
        obtain had | done_ := kept y had
        · obtain is | ⟨_,later⟩ := covers y had
          · cases is
            exact .inr (by rw [call]; simpa using no)
          · exact .inl later
        · exact .inr done_
  · rintro ⟨it,q⟩ y ⟨is,kept⟩ run
    dsimp only at is kept run
    subst is
    peel run with r step
    have covers := row_covers step
    obtain ⟨o,it'⟩ := r
    cases o with
    | none =>
      cases same run
      intro _ x had
      obtain had | done_ := kept x had
      · obtain is | ⟨no,_⟩ := covers x had
        · cases is
        · exact (no rfl).elim
      · exact done_
    | some x =>
      peel run with r call
      obtain ⟨b,q'⟩ := r
      obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
      · cases same run; exact nofun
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

/-! ## The maxima -/

/-- The row stays below both numbers. -/
def Below (most : Std.U32 × Std.U64) (x : Rela) : Prop := x.r_info.val / 2^32 ≤ most.1.val ∧ x.r_offset.val ≤ most.2.val

theorem widen_yields {a : Std.U32} {b : Std.U64} {x : Rela} : Yields (bounds.widen a b x) fun m =>
    Below m x ∧ ∀ y, Below (a,b) y → Below m y := by
  unfold bounds.widen
  refine Yields.next sym_yields fun s _ is => Yields.step ⟨_,rfl⟩ fun a' run => Yields.step ⟨_,rfl⟩ fun b' run' => Yields.value ?_
  cases same run
  cases same run'
  have first : (core.cmp.impls.OrdU32.max s a).val = max s.val a.val := by
    unfold core.cmp.impls.OrdU32.max
    split <;> scalar_tac
  have second : (core.cmp.impls.OrdU64.max b x.r_offset).val = max b.val x.r_offset.val := by
    unfold core.cmp.impls.OrdU64.max
    split <;> scalar_tac
  unfold Below
  dsimp only
  rw [first,second]
  exact ⟨by omega,fun y ⟨_,_⟩ => by omega⟩

/-- A loop over the elements of a slice, with what is known after `k` of them. -/
theorem slice_loop {T S α : Type} {l : Slice T} {P : α → Prop} {Inv : Nat → S → Prop}
    {body : core.slice.iter.Iter T × S → Result (ControlFlow (core.slice.iter.Iter T × S) α)}
    (goes : ∀ k s, k ≤ l.val.length → Inv k s → Yields (body (⟨l,k⟩,s)) fun r => match r with
      | .cont y => y.1 = ⟨l,k+1⟩ ∧ k < l.val.length ∧ Inv (k+1) y.2
      | .done z => P z) {s} (start : Inv 0 s) : Yields (loop body (⟨l,0⟩,s)) P := by
  refine Yields.loops (fun x => ∃ k, k ≤ l.val.length ∧ x.1 = ⟨l,k⟩ ∧ Inv k x.2) (fun x => l.val.length - x.1.i) ?_ _ ⟨0,Nat.zero_le _,rfl,start⟩
  rintro ⟨it,s⟩ ⟨k,le,rfl,inv⟩
  obtain ⟨r,run,is⟩ := goes k s le inv
  refine ⟨r,run,?_⟩
  cases r with
  | done z => exact is
  | cont y =>
    obtain ⟨next,lt,inv⟩ := is
    refine ⟨⟨k+1,lt,next,inv⟩,?_⟩
    rw [next]
    dsimp only
    omega

/-- One step over the elements of a slice. -/
theorem element_yields {T : Type} {l : Slice T} {k} : Yields (core.slice.iter.IteratorSliceIter.next ⟨l,k⟩) fun r =>
    (r.1 = none ∧ l.val.length ≤ k) ∨ ∃ x, r.1 = some x ∧ l.val[k]? = some x ∧ r.2 = ⟨l,k+1⟩ := by
  obtain ⟨⟨o,it'⟩,run⟩ := iter_returns (it := (⟨l,k⟩ : core.slice.iter.Iter T))
  exact ⟨_,run,take_ok run⟩

/-- No row lies above the maxima of its table. -/
theorem maxima_yields {T : Type} {inst : core.ops.function.FnMut T Rela Unit} (visits : ∀ c x, Returns (inst.call_mut c x)) {rows l v}
    (listed : Listed rows l) : Yields (bounds.maxima inst rows v) fun m => ∀ x ∈ l, Below m x := by
  have ends {m : Std.U32 × Std.U64} {k} (all : ∀ i x, i < k → l[i]? = some x → Below m x) (over_ : l.length ≤ k) : ∀ x ∈ l, Below m x := fun x mem => by
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
    exact all i x (by have := (List.getElem?_eq_some_iff.mp at_).1; omega) at_
  have goes {m m' : Std.U32 × Std.U64} {k x} (all : ∀ i x, i < k → l[i]? = some x → Below m x) (here : l[k]? = some x)
      (wide : Below m' x ∧ ∀ y, Below m y → Below m' y) : ∀ i x, i < k+1 → l[i]? = some x → Below m' x := fun i y lt at_ => by
    by_cases e : i = k
    · subst e; cases here.symm.trans at_; exact wide.1
    · exact wide.2 y (all i y (by omega) at_)
  unfold bounds.maxima
  cases rows with
  | Full s =>
    have listed : l = s.val := listed
    dsimp only
    refine Yields.step ⟨_,rfl⟩ fun it first => ?_
    cases same first
    unfold bounds.maxima_loop0
    refine slice_loop (l := s) (Inv := fun k (p : T × Std.U32 × Std.U64) => ∀ i x, i < k → l[i]? = some x → Below p.2 x) ?_ (fun _ _ no => absurd no (Nat.not_lt_zero _))
    rintro k ⟨v,a,b⟩ le all
    dsimp only at all ⊢
    unfold bounds.maxima_loop0.body
    refine Yields.next element_yields fun r _ is => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,over_⟩ | ⟨x,rfl,here,rfl⟩ := is
    · exact Yields.value (ends all (by rw [listed]; exact over_))
    · dsimp only [Std.uncurry]
      refine Yields.step (visits v x) fun p _ => ?_
      refine Yields.next widen_yields fun ⟨_,_⟩ _ wide => Yields.value ⟨rfl,(List.getElem?_eq_some_iff.mp here).1,goes all (by rw [listed]; exact here) wide⟩
  | Compact s =>
    have listed : List.Forall₂ (fun c x => CompactRela.decode c = ok x) s.val l := listed
    have long := listed.length_eq
    dsimp only
    refine Yields.step ⟨_,rfl⟩ fun it first => ?_
    cases same first
    unfold bounds.maxima_loop1
    refine slice_loop (l := s) (Inv := fun k (p : T × Std.U32 × Std.U64) => ∀ i x, i < k → l[i]? = some x → Below p.2 x) ?_ (fun _ _ no => absurd no (Nat.not_lt_zero _))
    rintro k ⟨v,a,b⟩ le all
    dsimp only at all ⊢
    unfold bounds.maxima_loop1.body
    refine Yields.next element_yields fun r _ is => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,over_⟩ | ⟨c,rfl,here,rfl⟩ := is
    · exact Yields.value (ends all (by rw [← long]; exact over_))
    · have lt := (List.getElem?_eq_some_iff.mp here).1
      have one := (List.forall₂_iff_get.mp listed).2 k lt (by rw [← long]; exact lt)
      simp only [List.get_eq_getElem,(List.getElem?_eq_some_iff.mp here).2] at one
      dsimp only [Std.uncurry]
      refine Yields.step ⟨_,one⟩ fun x again => ?_
      cases same (one.symm.trans again)
      refine Yields.step (visits v _) fun p _ => ?_
      refine Yields.next widen_yields fun ⟨_,_⟩ _ wide => Yields.value ⟨rfl,lt,goes all (List.getElem?_eq_getElem (by rw [← long]; exact lt)) wide⟩

/-! ## The report -/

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

theorem holds_listed {rows : Relocations} {l i x} (listed : Listed rows l) (start : Relocations.iter rows = ok i) (mem : x ∈ l) : Holds i x := by
  unfold Relocations.iter at start
  obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp mem
  cases rows with
  | Full s =>
    peel start with it first
    cases same first
    cases same start
    exact ⟨j,Nat.zero_le _,by rw [← show l = s.val from listed]; exact here⟩
  | Compact s =>
    peel start with it first
    cases same first
    cases same start
    have listed : List.Forall₂ (fun c x => CompactRela.decode c = ok x) s.val l := listed
    rw [List.forall₂_iff_get] at listed
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    have lt' : j < s.val.length := by rw [listed.1]; exact lt
    have one := listed.2 j lt' lt
    simp only [List.get_eq_getElem,is] at one
    exact ⟨j,Nat.zero_le _,_,List.getElem?_eq_getElem lt',one⟩

/-- A check that knows the maxima and reports nothing has seen no bad row. -/
theorem check_allocated_clean {nm n rows known} {size : Std.U64} {most} (known_ : ∀ l, Listed rows l → ∀ x ∈ l, Below most x) :
    Yields (bounds.check_allocated nm n rows known size most) fun r => r = .Ok () → ¬Astray n.val known size.val rows := by
  have test (c x) : Yields (bounds.check_allocated.closure.Insts.CoreOpsFunctionFnMutTupleShared5RelaBool.call_mut c x) fun r =>
      r.2 = c ∧ (r.1 = false → ¬((c.1 = false ∧ c.2.1.val ≤ x.r_info.val / 2^32) ∨ c.2.2.val < x.r_offset.val)) := by
    unfold bounds.check_allocated.closure.Insts.CoreOpsFunctionFnMutTupleShared5RelaBool.call_mut
    obtain ⟨b,i,i1⟩ := c
    dsimp only
    refine Yields.either (fun yes => Yields.value ⟨rfl,fun no => ?_⟩) fun no => ?_
    · have : ¬i1 < x.r_offset := by simpa using no
      have : ¬i1.val < x.r_offset.val := this
      simp [yes]; omega
    refine Yields.next sym_yields fun s _ is => ?_
    refine Yields.either (fun yes => Yields.value ⟨rfl,nofun⟩) fun less => ?_
    refine Yields.value ⟨rfl,fun no => ?_⟩
    have : ¬i1 < x.r_offset := by simpa using no
    have : ¬i1.val < x.r_offset.val := this
    have : ¬i.val ≤ s.val := less
    omega
  obtain ⟨i,start,r,run,clean⟩ : ∃ i, Relocations.iter rows = ok i ∧ ∃ r, core.iter.traits.iterator.Iterator.find.default
      iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela bounds.check_allocated.closure.Insts.CoreOpsFunctionFnMutTupleShared5RelaBool i (known,n,size) = ok r ∧
      (r.1 = none → ¬Astray n.val known size.val rows) := by
    obtain ⟨i,start⟩ := rows_iter_returns (r := rows)
    obtain ⟨r,run⟩ := rows_find_returns (pred := bounds.check_allocated.closure.Insts.CoreOpsFunctionFnMutTupleShared5RelaBool)
      (fun p x => (test p x).returns) (i := i) (p := (known,n,size))
    refine ⟨i,start,r,run,fun none_ ⟨l,listed,x,mem,bad⟩ => ?_⟩
    have failed := rows_find_none (fun x b q call => by
      obtain ⟨_,again,is,_⟩ := test (known,n,size) x
      cases same (again.symm.trans call)
      exact is) run none_ x (holds_listed listed start mem)
    obtain ⟨_,again,_,fine⟩ := test (known,n,size) x
    cases same (again.symm.trans failed)
    exact fine rfl bad
  obtain ⟨o,c⟩ := r
  unfold bounds.check_allocated
  obtain ⟨symbol,offset⟩ := most
  dsimp only
  repeat' refine Yields.either (fun _ => ?_) fun _ => ?_
  all_goals first
    | (refine Yields.step ⟨i,start⟩ fun _ again => ?_
       cases same (start.symm.trans again)
       refine Yields.step ⟨_,run⟩ fun _ again => ?_
       cases same (run.symm.trans again)
       dsimp only [Std.uncurry]
       cases o with
       | none => exact Yields.value fun _ => clean rfl
       | some x => yields <;> exact nofun)
    | (refine Yields.value fun _ ⟨l,listed,x,mem,bad⟩ => ?_
       obtain ⟨a,b⟩ := known_ l listed x mem
       dsimp only at a b
       have over_ : ¬offset.val > size.val := by assumption
       first
         | (subst known; obtain ⟨no,_⟩ | bad := bad
            · cases no
            · omega)
         | (have many : ¬symbol.val ≥ n.val := by assumption
            omega))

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
theorem walked_yields {T : Type} {inst : core.ops.function.FnMut T Rela Unit} (visits : ∀ c x, Returns (inst.call_mut c x)) {rows v} :
    Yields (bounds.Walked.scan inst rows v) fun w => ∀ nm n known (size : Std.U64), Yields (bounds.Walked.check w nm n known size) fun r =>
      ∀ e, r = .Err e → Astray n.val known size.val rows := by
  unfold bounds.Walked.scan
  obtain ⟨l,listed⟩ := listed_all rows
  exact Yields.step (maxima_yields visits listed).returns fun m _ => Yields.value fun nm n known size => check_allocated_yields

/-- After a check that reports nothing, each row of the table lies in its section and names a symbol that exists. -/
theorem checked_rows {T : Type} {inst : core.ops.function.FnMut T Rela Unit} (visits : ∀ c x, Returns (inst.call_mut c x)) {rows v w nm n known}
    {size : Std.U64} (scan : bounds.Walked.scan inst rows v = ok w) (check : bounds.Walked.check w nm n known size = ok (.Ok ())) {l}
    (listed : Listed rows l) : ∀ x ∈ l, (known = false → x.r_info.val / 2^32 < n.val) ∧ x.r_offset.val ≤ size.val := by
  unfold bounds.Walked.scan at scan
  peel scan with most walk
  cases same scan
  obtain ⟨r,run,clean⟩ := check_allocated_clean (nm := nm) (n := n) (known := known) (size := size) (rows := rows) (most := most) fun l listed => by
    obtain ⟨m,again,below⟩ := maxima_yields visits (v := v) listed
    cases same (again.symm.trans walk)
    exact below
  cases same (run.symm.trans check)
  have fine := clean rfl
  intro x mem
  refine ⟨fun unknown => ?_,?_⟩
  · by_contra no
    exact fine ⟨l,listed,x,mem,.inl ⟨unknown,by omega⟩⟩
  · by_contra no
    exact fine ⟨l,listed,x,mem,.inr (by omega)⟩

theorem unit_returns {T I : Type} {f : T → I → Result T} (h : ∀ c x, Returns (f c x)) (c x) : Returns (core.ops.function.FnMut.restoreUnit f c x) := by
  unfold core.ops.function.FnMut.restoreUnit
  exact step (h c x) fun _ _ => ParseReturns.value

theorem visit_table (c x) : Returns (check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple.call_mut c x) := by
  unfold check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple.call_mut
  through

theorem visit_one (c x) : Returns (check_one.closure.Insts.CoreOpsFunctionFnMutTupleRelaTuple.call_mut c x) := by
  unfold check_one.closure.Insts.CoreOpsFunctionFnMutTupleRelaTuple.call_mut
  through

theorem visits_table (c x) : Returns (core.ops.function.FnMut.call_mut check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple c x) := by
  unfold check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple; exact unit_returns visit_table c x

theorem visits_one (c x) : Returns (core.ops.function.FnMut.call_mut check_one.closure.Insts.CoreOpsFunctionFnMutTupleRelaTuple c x) := by
  unfold check_one.closure.Insts.CoreOpsFunctionFnMutTupleRelaTuple; exact unit_returns visit_one c x

/-- An error of the check of a table names a bad row. -/
theorem walked {rows w nm n known} {size : Std.U64} {e}
    (scan : bounds.Walked.scan check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple rows () = ok w)
    (check : bounds.Walked.check w nm n known size = ok (.Err e)) : Astray n.val known size.val rows := by
  obtain ⟨_,again,tells⟩ := walked_yields (rows := rows) (v := ()) visits_table
  cases same (again.symm.trans scan)
  obtain ⟨_,again,tells⟩ := tells nm n known size
  cases same (again.symm.trans check)
  exact tells _ rfl

@[returns ↓] theorem maxima_returns {rows} : Returns (bounds.Walked.scan check_table.closure_1.Insts.CoreOpsFunctionFnMutTupleRelaTuple rows ()) :=
  (walked_yields visits_table).returns

@[returns ↓] theorem table_check_returns {w nm n known size} : Returns (bounds.Walked.check w nm n known size) := check_allocated_yields.returns

theorem one_yields {nm n} {z : Relocations × Bool × Std.U64} : Yields (check_one nm n z) fun r =>
    ∀ e, r = .Err e → Astray n.val z.2.1 z.2.2.val z.1 := by
  obtain ⟨rows,known,size⟩ := z
  unfold check_one
  dsimp only [Std.uncurry]
  exact Yields.next (walked_yields visits_one) fun w _ tells => tells nm n known size

omit [Foreign σ] [Calls σ] in
/-- The parallel search finds one of the tables, or none. -/
theorem first_bad_in_parallel_yields {par nm n} {l : Slice (Relocations × Bool × Std.U64)} : Yields (first_bad_in_parallel par nm n l) fun o =>
    ∀ i, o = some i → i.val < l.val.length := by
  have test (x : Std.Usize × Relocations × Bool × Std.U64) : Returns
      (first_bad_in_parallel.closure.Insts.CoreOpsFunctionFnTupleShared8PairUsizeShared4TupleRelocationsBoolU64Bool.call (nm,n) x) := by
    unfold first_bad_in_parallel.closure.Insts.CoreOpsFunctionFnTupleShared8PairUsizeShared4TupleRelocationsBoolU64Bool.call
    obtain ⟨_,_,_,_⟩ := x
    exact step one_yields.returns fun r _ => by cases r <;> exact ⟨_,rfl⟩
  obtain ⟨g,all⟩ := answers test
  obtain ⟨ys,run,_,places⟩ := ParLaws.numbered_ok l.val 0 (by have := l.property; omega)
  unfold first_bad_in_parallel
  refine Yields.step ⟨_,rfl⟩ fun it a => Yields.step ⟨_,rfl⟩ fun ml b => Yields.step ⟨_,rfl⟩ fun e c => ?_
  cases same a
  cases same b
  cases same c
  have found := ParLaws.find_first_ok (fn := first_bad_in_parallel.closure.Insts.CoreOpsFunctionFnTupleShared8PairUsizeShared4TupleRelocationsBoolU64Bool)
    (nm,n) (ParLaws.gives_enumerate (inst := rayon.iter.len.MinLen.Insts.RayonIterIndexedParallelIterator
      (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Relocations × Bool × Std.U64))) (i := ⟨⟨par,l⟩⟩) (ParLaws.gives_iter par l) run) fun x _ => all x
  refine Yields.step ⟨_,found⟩ fun o again => ?_
  cases same (found.symm.trans again)
  cases first : ys.find? g with
  | none => exact ⟨_,rfl,nofun⟩
  | some x =>
    obtain ⟨i,z⟩ := x
    refine ⟨some i,by
      obtain ⟨_,_,_⟩ := z
      simp [core.option.Option.map,
        first_bad_in_parallel.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairUsizeShared4TupleRelocationsBoolU64Usize.call_once],fun j is => ?_⟩
    cases is
    have mem : i.val ∈ ys.map (·.1.val) := List.mem_map_of_mem (f := fun y : Std.Usize × Relocations × Bool × Std.U64 => y.1.val) (List.mem_of_find?_eq_some first)
    rw [places,List.mem_range'] at mem
    obtain ⟨k,lt,is⟩ := mem
    omega

/-- The search for a table with a bad row finds one of the tables, or none. -/
theorem first_bad_yields [Quiet σ] {par nm n} {l : Slice (Relocations × Bool × Std.U64)} : Yields (first_bad (σ := σ) par nm n l) fun o =>
    ∀ i, o = some i → i.val < l.val.length := by
  unfold first_bad
  refine Yields.step ⟨_,rfl⟩ fun it first => ?_
  cases same first
  refine Yields.step ?_ fun total _ => ?_
  · unfold first_bad_loop0
    refine (slice_loop (l := l) (P := fun _ => True) (Inv := fun _ (_ : Std.Usize) => True) ?_ trivial).returns
    rintro k sum le -
    unfold first_bad_loop0.body
    refine Yields.next element_yields fun r _ is => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨⟨t,b,z⟩,rfl,here,rfl⟩ := is
    · exact Yields.value trivial
    · dsimp only [Std.uncurry]
      refine Yields.step (by unfold Relocations.len; cases t <;> exact ⟨_,rfl⟩) fun _ _ => Yields.step ⟨_,rfl⟩ fun _ _ => Yields.value ⟨rfl,(List.getElem?_eq_some_iff.mp here).1,trivial⟩
  refine Yields.step (specified (p := fun _ => True) (by step*; all_goals (rcases System.Platform.numBits_eq with h | h <;> simp [h]))) fun limit _ => ?_
  refine Yields.step (either (fun _ => step Quiet.relocation_threads fun _ _ => value) fun _ => value) fun many _ => ?_
  refine Yields.either (fun _ => first_bad_in_parallel_yields) fun _ => ?_
  refine Yields.step ⟨_,rfl⟩ fun it0 a => Yields.step ⟨_,rfl⟩ fun it b => ?_
  cases same a
  cases same b
  unfold first_bad_loop1
  refine Yields.loops (fun x => ∃ k, Before l k x) (fun x => l.val.length - x.count.val) ?_ _ ⟨0,rfl,rfl⟩
  rintro it ⟨k,at_⟩
  unfold first_bad_loop1.body
  refine Yields.next (numbered_yields at_) fun r _ is => ?_
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,_⟩ | ⟨i,⟨t,b,z⟩,rfl,pos,here,at'⟩ := is
  · exact Yields.value nofun
  have lt := (List.getElem?_eq_some_iff.mp here).1
  dsimp only [Std.uncurry]
  refine Yields.next one_yields fun r _ _ => Yields.step (by cases r <;> exact ⟨_,rfl⟩) fun bad _ => ?_
  refine Yields.either (fun _ => Yields.value fun j is => by cases is; omega) fun _ => Yields.value ⟨⟨k+1,at'⟩,?_⟩
  have := at_.2
  have := at'.2
  dsimp only at *
  omega

/-- The check of the tables that were left for later reports a bad row of one of them. -/
theorem deferred_yields [Quiet σ] {par nm n} {l : Slice (Relocations × Bool × Std.U64)} : Yields (check_deferred (σ := σ) par nm n l) fun r =>
    ∀ e, r = .Err e → ∃ z ∈ l.val, Astray n.val z.2.1 z.2.2.val z.1 := by
  unfold check_deferred
  refine Yields.next first_bad_yields fun o _ inside => ?_
  cases o with
  | none => exact Yields.value nofun
  | some i =>
  have inside := inside i rfl
  refine Yields.step (slot_there inside) fun z at_ => ?_
  have mem : z ∈ l.val := List.mem_of_getElem? (at_ok at_)
  obtain ⟨rows,known,size⟩ := z
  unfold check_one
  dsimp only [Std.uncurry]
  refine Yields.next (walked_yields visits_one) fun w _ tells => ?_
  obtain ⟨r,check,bad⟩ := tells nm n known size
  exact ⟨r,check,fun e is => ⟨_,mem,bad e is⟩⟩

@[returns ↓] theorem deferred_returns [Quiet σ] {par nm n l} : Returns (check_deferred (σ := σ) par nm n l) := deferred_yields.returns

#print axioms check_allocated_yields
#print axioms checked_rows
#print axioms deferred_yields

end bald_input_parse
