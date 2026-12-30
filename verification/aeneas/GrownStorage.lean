import GrownEvents
import ParLaws

/-! In LLD mode, tentative storage grows to the size of each library's variable of its name, or gives way to the first one. This has the loops over the libraries
for one name. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_resolve_dso_commons
open bald_dso_definitions (DsoSym)
open bald_dynamic (SharedObject)
open bald_resolve_types (Global Definition PositionalHistory)
open bald_input_types (GlobalId)
open GrownEvents
open ForLoops (over left numbered reads reads_numbered)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the libraries define under each name. `aligns` is the alignment of a variable, by its address and section. -/
structure Told (defs : Slice Std.U8 → SharedObject (σ := σ) → Option DsoSym) (aligns : SharedObject (σ := σ) → DsoSym → Nat) : Prop where
  definition : ∀ n u, u.definition n = ok (defs n u)
  alignment : ∀ u d a, u.copy_alignment d = ok a → a.val = aligns u d

/-- The size after the libraries, in any order. -/
def grownSize (defs : SharedObject (σ := σ) → Option DsoSym) (us : List (SharedObject (σ := σ))) (size : Nat) : Nat :=
  us.foldl (fun s u => match defs u with | some d => max s d.size.val | none => s) size

/-- A weak definition, a function and a thread-local variable leave the storage as it is. -/
def enlarges (d : DsoSym) : Bool := !d.weak && !(d.sym_type == 2#u8 || d.sym_type == 10#u8 || d.sym_type == 6#u8)

/-- The alignment after the libraries. -/
def grownAlign (defs : SharedObject (σ := σ) → Option DsoSym) (aligns : SharedObject (σ := σ) → DsoSym → Nat) (us : List (SharedObject (σ := σ))) (align : Nat) : Nat :=
  us.foldl (fun a u => match defs u with | some d => if enlarges d then max a (aligns u d) else a | none => a) align

private theorem max_val (a b : Std.U64) : (core.cmp.impls.OrdU64.max a b).val = max a.val b.val := by
  unfold core.cmp.impls.OrdU64.max; split <;> scalar_tac

omit [Calls σ] in
theorem enlarges_exact (u : SharedObject (σ := σ)) (d : DsoSym) : u.enlarges_common d = ok (enlarges d) := by
  unfold SharedObject.enlarges_common enlarges
  cases d.weak with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true,ite_false,Bool.not_false,Bool.true_and]
    split
    all_goals first | (simp_all; decide) | (simp_all; exact ⟨‹_›,‹_›,‹_›⟩)

theorem sizes_exact {defs : Slice Std.U8 → SharedObject (σ := σ) → Option DsoSym} {aligns} (told : Told defs aligns) {n} {us : Slice (SharedObject (σ := σ))}
    {size out : Std.U64} (ran : lld.grow_loop1_loop1 ⟨us,0⟩ n size = ok out) : out.val = grownSize (defs n) us.val size.val := by
  unfold lld.grow_loop1_loop1 at ran
  refine over (rem := left) (inv := fun seen (z : Std.U64) => z.val = grownSize (defs n) seen size.val) (post := fun z => z.val = grownSize (defs n) us.val size.val) ran rfl ?_
  intro seen it z r cut here run
  unfold lld.grow_loop1_loop1.body at run
  obtain ⟨⟨o,it'⟩,took,run⟩ := bound run
  have step := reads _ _ _ took
  cases o with
  | none => cases same run; exact ⟨step,id⟩
  | some u =>
    obtain ⟨d,def_,run⟩ := bound run
    cases same (def_.symm.trans (told.definition n u))
    cases is : defs n u with
    | none => rw [is] at run; cases same run; exact ⟨u,step,by simp [grownSize,is] at here ⊢; exact here⟩
    | some d =>
      rw [is] at run
      obtain ⟨z',lifted,run⟩ := bound run
      cases same lifted; cases same run
      exact ⟨u,step,by rw [max_val,here]; simp [grownSize,is]⟩

theorem aligns_exact {defs : Slice Std.U8 → SharedObject (σ := σ) → Option DsoSym} {aligns} (told : Told defs aligns) {n} {us : Slice (SharedObject (σ := σ))}
    {align out : Std.U64} (ran : lld.grow_loop1_loop0 ⟨us,0⟩ n align = ok out) : out.val = grownAlign (defs n) aligns us.val align.val := by
  unfold lld.grow_loop1_loop0 at ran
  refine over (rem := left) (inv := fun seen (z : Std.U64) => z.val = grownAlign (defs n) aligns seen align.val)
    (post := fun z => z.val = grownAlign (defs n) aligns us.val align.val) ran rfl ?_
  intro seen it z r cut here run
  unfold lld.grow_loop1_loop0.body at run
  obtain ⟨⟨o,it'⟩,took,run⟩ := bound run
  have step := reads _ _ _ took
  cases o with
  | none => cases same run; exact ⟨step,id⟩
  | some u =>
    obtain ⟨d,def_,run⟩ := bound run
    cases same (def_.symm.trans (told.definition n u))
    obtain ⟨kept,filter,run⟩ := bound run
    cases is : defs n u with
    | none =>
      rw [is] at filter
      cases same filter
      cases same run
      exact ⟨u,step,by simp [grownAlign,is] at here ⊢; exact here⟩
    | some d =>
      rw [is] at filter
      obtain ⟨b,asks,filter⟩ := bound filter
      have asks : u.enlarges_common d = ok b := asks
      cases same (asks.symm.trans (enlarges_exact u d))
      cases yes : enlarges d with
      | false =>
        rw [yes] at filter
        cases same filter; cases same run
        exact ⟨u,step,by simp [grownAlign,is,yes] at here ⊢; exact here⟩
      | true =>
        rw [yes] at filter
        cases same filter
        obtain ⟨a,al,run⟩ := bound run
        obtain ⟨z',lifted,run⟩ := bound run
        cases same lifted; cases same run
        exact ⟨u,step,by rw [max_val,here,told.alignment _ _ _ al]; simp [grownAlign,is,yes]⟩

/-- An event with its place as plain numbers. -/
def view (e : Ev) : Nat × Nat × lld.Event := (e.1.val,e.2.1.val,e.2.2)

/-- The place of an input in the command. -/
def rank (ranks : Slice Std.Usize) (k : Nat) : Nat := ((ranks.val[k]?).map (·.val)).getD k

/-- A library's definition of the name, at its place. -/
def libraryEvent (defs : SharedObject (σ := σ) → Option DsoSym) (ranks : Slice Std.Usize) (x : SharedObject (σ := σ) × Nat) : Option (Nat × Nat × lld.Event) :=
  (defs x.1).map fun d => (rank ranks x.2,0,lld.Event.Shared d.size)

theorem ranked {ranks : Slice Std.Usize} {k i : Std.Usize} {o o' : Option Std.Usize} (got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.Usize) ranks k = ok o)
    (copied : core.option.Option.copied core.marker.CopyUsize o = ok o') (is : lift (core.option.Option.unwrap_or o' k) = ok i) : i.val = rank ranks k.val := by
  have got : ranks.val[k.val]? = o := by simpa [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice] using got
  have copied : o = o' := by cases o <;> simpa [core.option.Option.copied] using copied
  cases same is
  subst copied got
  unfold rank
  cases ranks.val[k.val]? <;> rfl

theorem library_events {defs : Slice Std.U8 → SharedObject (σ := σ) → Option DsoSym} {aligns} (told : Told defs aligns) {n} {us : Slice (SharedObject (σ := σ))}
    {ranks : Slice Std.Usize} {events out : alloc.vec.Vec Ev} (ran : lld.grow_loop1_loop2 ⟨⟨us,0⟩,0#usize⟩ ranks n events = ok out) :
    ∃ l, out.val = events.val ++ l ∧ l.map view = us.val.zipIdx.filterMap (libraryEvent (defs n) ranks) := by
  unfold lld.grow_loop1_loop2 at ran
  refine over (rem := numbered) (inv := fun seen (z : alloc.vec.Vec Ev) => ∃ l, z.val = events.val ++ l ∧ l.map view = seen.filterMap (libraryEvent (defs n) ranks))
    (post := fun z => ∃ l, z.val = events.val ++ l ∧ l.map view = us.val.zipIdx.filterMap (libraryEvent (defs n) ranks)) ran
    ⟨[],by simp,rfl⟩ ?_
  intro seen it z r cut here run
  unfold lld.grow_loop1_loop2.body at run
  obtain ⟨⟨o,it'⟩,took,run⟩ := bound run
  have step := reads_numbered _ _ _ took
  cases o with
  | none => cases same run; exact ⟨step,id⟩
  | some p =>
    obtain ⟨k,u⟩ := p
    obtain ⟨d,def_,run⟩ := bound run
    cases same (def_.symm.trans (told.definition n u))
    obtain ⟨l,eq,seen_⟩ := here
    cases is : defs n u with
    | none => rw [is] at run; cases same run; exact ⟨_,step,l,eq,by simp [libraryEvent,is,seen_]⟩
    | some d =>
      rw [is] at run
      obtain ⟨o1,got,run⟩ := bound run
      obtain ⟨o2,copied,run⟩ := bound run
      obtain ⟨i,is_,run⟩ := bound run
      obtain ⟨z',push,run⟩ := bound run
      cases same run
      refine ⟨_,step,l ++ [(i,0#usize,lld.Event.Shared d.size)],by rw [pushed _ push,eq]; simp,?_⟩
      simp [seen_,libraryEvent,is,view,ranked got copied is_]

/-- The walk found a weak definition of the name before its tentative storage. -/
def Interrupted (history : List PositionalHistory) (globals : List (Global (σ := σ))) (k : Std.U32) : Prop :=
  (∃ f, PositionalHistory.WeakDefinition k f ∈ history) ∧ ∃ g s a, globals[k.val]? = some g ∧ g.def = .Common s a

omit [Calls σ] in
open Classical in
theorem interrupted_exact {history : Slice PositionalHistory} {globals : alloc.vec.Vec (Global (σ := σ))} {m : Events}
    (ran : lld.grow_loop0 ⟨history,0⟩ globals ⟨[]⟩ = ok m) :
    Once m ∧ ∀ k, heard m k = if Interrupted history.val globals.val k then some [] else none := by
  unfold lld.grow_loop0 at ran
  refine over (rem := left) (inv := fun seen (m : Events) => Once m ∧ ∀ k, heard m k = if Interrupted seen globals.val k then some [] else none)
    (post := fun m => Once m ∧ ∀ k, heard m k = if Interrupted history.val globals.val k then some [] else none) ran
    ⟨by simp [Once],fun k => by simp [heard,Interrupted]⟩ ?_
  intro seen it m r cut here run
  unfold lld.grow_loop0.body at run
  obtain ⟨⟨o,it'⟩,took,run⟩ := bound run
  have step := reads _ _ _ took
  cases o with
  | none => cases same run; exact ⟨step,id⟩
  | some h =>
    have quiet (no : ∀ k f, h = .WeakDefinition k f → ¬∃ g s a, globals.val[k.val]? = some g ∧ g.def = .Common s a) :
        ∀ k, Interrupted (seen ++ [h]) globals.val k ↔ Interrupted seen globals.val k := by
      intro k
      unfold Interrupted
      constructor
      · rintro ⟨⟨f,mem⟩,at_⟩
        rcases List.mem_append.mp mem with mem | mem
        · exact ⟨⟨f,mem⟩,at_⟩
        · exact absurd at_ (no k f (List.mem_singleton.mp mem).symm)
      · rintro ⟨⟨f,mem⟩,at_⟩; exact ⟨⟨f,List.mem_append_left _ mem⟩,at_⟩
    cases h with
    | Demand | CommonDefinition =>
      cases same run
      exact ⟨_,step,here.1,fun k => by rw [here.2,if_congr (quiet (fun _ _ e => by cases e) k) rfl rfl]⟩
    | WeakDefinition g f =>
      obtain ⟨i,idx,run⟩ := bound run
      cases same idx
      obtain ⟨x,got_,run⟩ := bound run
      have at_ := got _ got_
      obtain ⟨b,common,run⟩ := bound run
      have at_ : globals.val[g.val]? = some x := by simpa using at_
      cases b with
      | false =>
        cases same run
        refine ⟨_,step,here.1,fun k => (here.2 k).trans (if_congr (quiet (fun j f' e => ?_) k) rfl rfl).symm⟩
        cases e
        rintro ⟨y,s,a,there,is⟩
        cases Option.some.inj (there.symm.trans at_)
        rw [is] at common; cases same common
      | true =>
        have is : ∃ s a, x.def = .Common s a := by
          cases c : x.def <;> rw [c] at common <;> first | exact ⟨_,_,rfl⟩ | cases same common
        obtain ⟨⟨e,back⟩,entry,run⟩ := bound run
        obtain ⟨⟨v,back'⟩,value,run⟩ := bound run
        cases same run
        obtain ⟨once,now⟩ := opened entry value here.1
        refine ⟨_,step,once,fun k => ?_⟩
        rw [now]
        obtain ⟨s,a,is⟩ := is
        by_cases eq : k = g
        · subst eq
          have yes : Interrupted (seen ++ [.WeakDefinition k f]) globals.val k := ⟨⟨f,List.mem_append_right _ List.mem_cons_self⟩,x,s,a,at_,is⟩
          rw [ite_eq_left yes,ite_eq_left rfl,here.2]
          split <;> rfl
        · rw [ite_eq_right eq,here.2]
          refine if_congr ?_ rfl rfl
          unfold Interrupted
          simp [eq]

#print axioms sizes_exact
#print axioms aligns_exact
#print axioms library_events
#print axioms interrupted_exact
end bald_resolve_dso_commons
