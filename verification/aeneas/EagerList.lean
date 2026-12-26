import EagerLibrary
import SortBlocks

/-! **`eager::collect` lists the symbols of the named files in the order in which the scan reads them**, on one thread and on several. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_group_growing (EagerName)
open bald_resolve_extract_pipeline.bald_input_types (ObjectFile)
open bald_resolve_extract_pipeline.bald_resolve_extract_types (ExtractionInput ExtractionView)
open bald_resolve_extract_pipeline.bald_resolve_scan_order (Visit ScanOrder)
namespace EagerList
open GroupNotes (Eager Kind)
open EagerRows (Names Said)
open PartialLoop (bound Gives)
open SortBlocks (upto)
variable {σ : Type} [Foreign σ] [Calls σ]
variable {T R K : Type}

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- When the scan reads input `i`. -/
def visitOf (o : ScanOrder) (i : Nat) : Visit := ⟨(o.rank.val[i]?).getD 0#u32, 0#u32, (o.start.val[i]?).getD 0#u32⟩

theorem read_exact {o : ScanOrder} {i : Std.Usize} {v} (run : o.read i = ok v) : v = visitOf o i.val := by
  unfold ScanOrder.read at run
  obtain ⟨r, h1, run⟩ := bound run
  obtain ⟨s, h2, run⟩ := bound run
  cases ok_inj run
  have h1 := PartialLoop.got _ h1
  have h2 := PartialLoop.got _ h2
  simp only [visitOf, h1, h2, Option.getD_some]

/-- The events of one input: those of an object's global symbols, those of a shared library, or none for an archive member. -/
def Rows (ext : ExtractionInput (σ := σ) T) (names : Names R) (rename : R) (v : Visit) (f : T) (l : List Eager) : Prop :=
  (∃ obj, ext.extraction_view f = ok (.Object obj) ∧ List.Forall₂ (Said (σ := σ) names rename obj v) (obj.symbols.val.drop obj.first_global.val) l) ∨
    ((∃ a b c d, ext.extraction_view f = ok (.Summary a b c d true)) ∧ l = []) ∨
    ∃ dso ks kept, ext.extraction_view f = ok (.Dso dso) ∧ EagerLibrary.Lists dso.defs ks ∧ ext.group_input_kept f = ok kept ∧
      if dso.as_needed = true ∧ kept = false then l = [] else EagerLibrary.Tells (σ := σ) names rename dso ks v l

/-- All events of an input have its visit. -/
theorem Rows.visit {ext : ExtractionInput (σ := σ) T} {names : Names R} {rename : R} {v : Visit} {f : T} {l : List Eager} (h : Rows ext names rename v f l) : ∀ a ∈ l, a.1 = v := by
  have of {S : Type} {P : S → Eager → Prop} (one : ∀ s e, P s e → e.1 = v) {ss : List S} {l : List Eager} (each : List.Forall₂ P ss l) : ∀ a ∈ l, a.1 = v := by
    induction each with
    | nil => intro _ h; cases h
    | cons p _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact one _ _ p
      · exact ih a ha
  rcases h with ⟨_, _, each⟩ | ⟨_, rfl⟩ | ⟨dso, ks, kept, _, _, _, what⟩
  · exact of (fun _ _ p => p.1) each
  · intro _ h; cases h
  · split at what
    · subst what; intro _ h; cases h
    · obtain ⟨l1, l2, rfl, e1, e2⟩ := what
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact of (fun _ _ p => p.1) e1 a ha
      · exact of (fun _ _ p => p.1) e2 a ha

/-- The inputs are objects, shared libraries and members of archives, and no input waits for a later pass. -/
structure Static (ext : ExtractionInput (σ := σ) T) (files : List T) : Prop where
  kinds : ∀ f ∈ files, ∀ w, ext.extraction_view f = ok w → (∃ obj, w = .Object obj) ∨ (∃ a b c d, w = .Summary a b c d true) ∨ ∃ dso ks, w = .Dso dso ∧ EagerLibrary.Lists (σ := σ) dso.defs ks
  first : ∀ f ∈ files, ∀ p, ext.group_event_pass f = ok p → p = 0#u32

variable {ext : ExtractionInput (σ := σ) T} {names : Names R} {keeps : core.ops.function.Fn K EagerName Bool} {rename : R} {keep : K}

theorem file_exact (all : ∀ n, keeps.call keep n = ok true) {files : List T} (static : Static ext files) {par f} (here : f ∈ files) {v : Visit} (first : v.pass = 0#u32) {E E' : alloc.vec.Vec Eager}
    (run : bald_resolve_group_growing.eager.file_events ext names keeps par f v (none, rename, keep) E = ok E') :
    ∃ l, E'.val = E.val ++ l ∧ Rows ext names rename v f l := by
  unfold bald_resolve_group_growing.eager.file_events at run
  obtain ⟨w, view, run⟩ := bound run
  rcases static.kinds f here w view with ⟨obj, rfl⟩ | ⟨a, b, c, d, rfl⟩ | ⟨dso, ks, rfl, lists⟩
  · obtain ⟨p, pass, run⟩ := bound run
    cases static.first f here p pass
    have run := (Straight.pass (x := v) (by unfold Visit.with_group_pass; rw [← first]) _).symm.trans run
    obtain ⟨l, h, each⟩ := EagerRows.object_exact all run
    exact ⟨l, h, .inl ⟨obj, view, each⟩⟩
  · cases ok_inj run
    exact ⟨[], by simp, .inr (.inl ⟨⟨a, b, c, d, view⟩, rfl⟩)⟩
  · obtain ⟨kept, called, run⟩ := bound run
    obtain ⟨p, pass, run⟩ := bound run
    cases static.first f here p pass
    have run := (Straight.pass (x := v) (by unfold Visit.with_group_pass; rw [← first]) _).symm.trans run
    obtain ⟨l, h, each⟩ := EagerLibrary.library_exact all lists run
    exact ⟨l, h, .inr (.inr ⟨dso, ks, kept, view, lists, called, each⟩)⟩

/-- `ls` has the events of each of the first inputs. -/
def Has (ext : ExtractionInput (σ := σ) T) (names : Names R) (rename : R) (o : ScanOrder) (files : List T) (ls : List (List Eager)) : Prop :=
  ∀ (i : Nat) f, files[i]? = some f → i < ls.length → Rows ext names rename (visitOf o i) f (ls[i]?.getD [])

theorem Has.snoc {o : ScanOrder} {files : List T} {ls : List (List Eager)} {f l} (h : Has ext names rename o files ls) (at_ : files[ls.length]? = some f) (r : Rows ext names rename (visitOf o ls.length) f l) :
    Has ext names rename o files (ls ++ [l]) := by
  intro i g hg lt
  rw [List.length_append, List.length_singleton] at lt
  rcases Nat.lt_or_ge i ls.length with h1 | h1
  · rw [List.getElem?_append_left h1]; exact h i g hg h1
  · have : i = ls.length := by omega
    subst this
    cases Option.some.inj (at_.symm.trans hg)
    simpa using r

abbrev Walk (T : Type) := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)

/-- One thread reads the inputs one after the other. -/
theorem serial_rows (all : ∀ n, keeps.call keep n = ok true) {files : Slice T} (static : Static ext files.val) {par} {o : ScanOrder}
    {body : Walk T × alloc.vec.Vec Eager → Result (ControlFlow (Walk T × alloc.vec.Vec Eager) (alloc.vec.Vec Eager))}
    (steps : ∀ it E, body (it, E) = (do
      let (x, it') ← core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it
      match x with
      | none => ok (done E)
      | some (index, file) => do
        let v ← o.read index
        let E' ← bald_resolve_group_growing.eager.file_events ext names keeps par file v (none, rename, keep) E
        ok (cont (it', E'))))
    {E : alloc.vec.Vec Eager} (run : loop body (⟨⟨files, 0⟩, 0#usize⟩, alloc.vec.Vec.new Eager) = ok E) :
    ∃ ls, ls.length = files.val.length ∧ Has ext names rename o files.val ls ∧ E.val = ls.flatten := by
  refine PartialLoop.returns (inv := fun x : Walk T × alloc.vec.Vec Eager => ∃ ls : List (List Eager), x.1.count.val = ls.length ∧ files.val.drop ls.length = LoopWalk.items x.1.iter ∧
      ls.length ≤ files.val.length ∧ Has ext names rename o files.val ls ∧ x.2.val = ls.flatten) (post := fun E => ∃ ls : List (List Eager), ls.length = files.val.length ∧ Has ext names rename o files.val ls ∧ E.val = ls.flatten)
    ?_ ⟨[], rfl, by simp [LoopWalk.items], Nat.zero_le _, fun i f _ lt => absurd lt (Nat.not_lt_zero i), rfl⟩ run
  clear run
  rintro ⟨it, F⟩ r ⟨ls, count, rest, le, has, sofar⟩ step
  dsimp only at count rest sofar
  rw [steps] at step
  obtain ⟨⟨x, it'⟩, nx, step⟩ := bound step
  rcases EagerRows.numbered_next nx with ⟨e, rfl⟩ | ⟨f, e, rfl, more⟩
  · cases ok_inj step
    rw [e] at rest
    exact ⟨ls, Nat.le_antisymm le (List.drop_eq_nil_iff.mp rest), has, sofar⟩
  · obtain ⟨v, read_, step⟩ := bound step
    obtain ⟨F', add, step⟩ := bound step
    cases ok_inj step
    have hv := read_exact read_
    rw [count] at hv
    rw [e] at rest
    have here : files.val[ls.length]? = some f := by
      have := congrArg (·[0]?) rest
      simpa using this
    obtain ⟨l, el, rows⟩ := file_exact all static (List.mem_of_getElem? here) (by rw [hv]; rfl) add
    rw [hv] at rows
    refine ⟨ls ++ [l], by dsimp only; rw [more, count]; simp, ?_, by have := (List.getElem?_eq_some_iff.mp here).1; simp; omega, has.snoc here rows, by dsimp only; rw [el, sofar]; simp⟩
    have := congrArg List.tail rest
    rw [List.tail_drop] at this
    simpa using this
#print axioms serial_rows

/-! ### Several threads -/
/-- What `for_each_par` leaves in the lists, whichever way its parts run. -/
theorem written_par {α F : Type} {par : bald_par.Par} {s : Slice α} {fn : bald_par.Writes F (bald_par.Par × (Std.Usize × α)) α} {f : F} {e : rayon.iter.enumerate.Enumerate (rayon.slice.IterMut α)}
    (run : bald_par.ParIteratorExt.for_each_par.default (bald_par.ParIteratorExt.Blanket (rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item (rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT α))) fn ⟨⟨par, s⟩⟩ f = ok e) :
    e.base.slice.val.length = s.val.length ∧ ∀ (n : Nat) x, s.val[n]? = some x → ∃ (p : bald_par.Par) (i : Std.Usize) (y : α), i.val = n ∧ fn.call f (p, (i, x)) = ok y ∧ e.base.slice.val[n]? = some y := by
  obtain ⟨items, drive, run⟩ := bound run
  obtain ⟨out, all, run⟩ := bound run
  obtain ⟨base, put, run⟩ := bound run
  cases ok_inj run
  have room := s.property
  obtain ⟨ys, num, at_, places⟩ := ParLaws.numbered_ok s.val 0 (by omega)
  have h := ParLaws.driven (ParLaws.gives_enumerate (ParLaws.gives_iter_mut par s) num) drive
  rw [h] at all
  have each_ : ∀ (xs : List (Std.Usize × α)) (m : Nat) (out : List α), bald_par.eachAt (fun k x => fn.call f (items.par.child k, x)) m xs = ok out →
      out.length = xs.length ∧ ∀ (n : Nat) x, xs[n]? = some x → ∃ p y, fn.call f (p, x) = ok y ∧ out[n]? = some y := by
    intro xs
    induction xs with
    | nil => intro m out run; cases ok_inj run; exact ⟨rfl, fun n x no => by simp at no⟩
    | cons x xs ih =>
      intro m out run
      obtain ⟨y, one, run⟩ := bound run
      obtain ⟨rest, more, run⟩ := bound run
      cases ok_inj run
      obtain ⟨len, others⟩ := ih _ _ more
      refine ⟨by simp [len], fun n z hz => ?_⟩
      cases n with
      | zero => cases (Option.some.inj hz : x = z); exact ⟨_, y, one, rfl⟩
      | succ n => simpa using others n z (by simpa using hz)
  obtain ⟨len, each_⟩ := each_ _ _ _ all
  have put : (if h : out.length = s.val.length then ok ({ (⟨par, s⟩ : rayon.slice.IterMut α) with slice := .from out (h ▸ s.property) }) else fail .panic) = ok base := put
  split at put
  · rename_i same
    cases ok_inj put
    refine ⟨by simpa using same, fun n x hx => ?_⟩
    obtain ⟨hn, ex⟩ := List.getElem?_eq_some_iff.mp hx
    have ly : ys.length = s.val.length := by rw [← at_, List.length_map]
    have hy : ys[n]? = some (ys[n]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have e2 : (ys[n]'(by omega)).2 = x := by
      have := congrArg (·[n]?) at_
      simpa [hy, hx] using this
    have e1 : (ys[n]'(by omega)).1.val = n := by
      have := congrArg (·[n]?) places
      simpa [hy, hn] using this
    obtain ⟨p, y, call, there⟩ := each_ n _ hy
    exact ⟨p, _, y, e1, by rw [← e2]; exact call, by simpa using there⟩
  · simp at put

theorem clone_new {α : Type} (c : core.clone.Clone α) : (core.clone.CloneallocvecVec c).clone (alloc.vec.Vec.new α) = ok (alloc.vec.Vec.new α) := by
  obtain ⟨s, run, e⟩ := Straight.result (Slice.clone_spec (clone := c.clone) (s := (alloc.vec.Vec.new α).slice) fun x hx => by cases hx)
  exact (Straight.pass run _).trans (by rw [← e])

/-- Several threads read the inputs at once, each into a list of its own. -/
theorem files_exact (all : ∀ n, keeps.call keep n = ok true) {files : Slice T} (static : Static ext files.val) {par} {o : ScanOrder} {inputs : alloc.vec.Vec (alloc.vec.Vec Eager)}
    (run : bald_resolve_group_growing.eager.events_by_file ext names keeps par files o (none, rename, keep) = ok inputs) :
    inputs.val.length = files.val.length ∧ Has ext names rename o files.val (inputs.val.map (·.val)) := by
  unfold bald_resolve_group_growing.eager.events_by_file at run
  obtain ⟨start, made, run⟩ := bound run
  have empty : start.val = List.replicate files.val.length (alloc.vec.Vec.new Eager) := by
    obtain ⟨v, make, is, _⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneallocvecVec
      (core.clone.CloneTuple3 bald_resolve_scan_order.Visit.Insts.CoreCloneClone EagerName.Insts.CoreCloneClone bald_resolve_group_growing.Event.Insts.CoreCloneClone)) (alloc.vec.Vec.new Eager) (Slice.len files) (clone_new _))
    cases ok_inj (make.symm.trans made)
    exact is
  have run := (Straight.pass (x := alloc.vec.Vec.deref_mut start) rfl _).symm.trans run
  obtain ⟨⟨im, back⟩, h, run⟩ := bound run
  obtain ⟨_, hi, h⟩ := bound (show (do let i ← ok (⟨par, (alloc.vec.Vec.deref_mut start).1⟩ : rayon.slice.IterMut (alloc.vec.Vec Eager)); ok (i, rayon.slice.IterMut.slice)) = ok (im, back) from h)
  cases ok_inj hi
  cases ok_inj h
  obtain ⟨⟨en, back1⟩, h, run⟩ := bound run
  cases ok_inj h
  obtain ⟨e, wrote, run⟩ := bound run
  cases ok_inj run
  obtain ⟨size, each⟩ := written_par wrote
  have first : (alloc.vec.Vec.deref_mut start).1.val = start.val := rfl
  rw [first, empty] at size each
  rw [List.length_replicate] at size
  refine ⟨size, fun i f hf _ => ?_⟩
  have lt := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨p, n, y, en_, call, there⟩ := each i (alloc.vec.Vec.new Eager) (by rw [List.getElem?_replicate, ite_eq_left lt])
  obtain ⟨f', got_, call⟩ := bound call
  obtain ⟨v, read_, call⟩ := bound call
  have same : files.val[n.val]? = some f' := by
    unfold Slice.index_usize at got_
    split at got_
    · simp at got_
    · rename_i z eq; cases ok_inj got_; exact eq
  rw [en_, hf] at same
  cases Option.some.inj same
  have hv := read_exact read_
  obtain ⟨l, el, rows⟩ := file_exact all static (List.mem_of_getElem? hf) (by rw [hv]; rfl) call
  rw [hv, en_] at rows
  have : ((e.base.slice.val.map (·.val))[i]?).getD [] = l := by
    rw [List.getElem?_map, there]
    show y.val = l
    rw [el]; rfl
  refine cast (congrArg _ this.symm) rows

/-! ### The order of the scan -/
theorem visit_order {β : Type} {key : β → Visit} {cmp : β → β → Result Ordering} {l : List β} (keyed : ∀ a ∈ l, ∀ b ∈ l, cmp a b = bald_resolve_scan_order.Visit.Insts.CoreCmpOrd.cmp (key a) (key b)) :
    bald_par.sort.Order cmp l fun a b => decide (GroupNotes.place (key a) < GroupNotes.place (key b)) := by
  refine ⟨fun a ha b hb => ⟨_, (keyed a ha b hb).trans (GroupNotes.cmp_exact _ _), ?_⟩, fun a _ b _ h => ?_, fun a _ b _ c _ h1 h2 => ?_⟩
  · simp [Nat.compare_eq_lt]
  · simp at h ⊢; omega
  · simp at h1 h2 ⊢; omega

/-- The inputs in the order in which the scan reads them. -/
def inOrder (o : ScanOrder) (n : Nat) : List Nat := (List.range n).mergeSort (upto fun i => GroupNotes.place (visitOf o i))

section
variable {o : ScanOrder} {files : List T} {ls : List (List Eager)}

/-- The events of input `i`. -/
def eventsOf (ls : List (List Eager)) (i : Nat) : List Eager := (ls[i]?).getD []

theorem all_events : ls = (List.range ls.length).map (eventsOf ls) := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map]
  rcases Nat.lt_or_ge i ls.length with h | h
  · rw [List.getElem?_range h, List.getElem?_eq_getElem h]; simp [eventsOf, h]
  · rw [List.getElem?_eq_none h, List.getElem?_eq_none (by simpa using h)]; rfl

/-- All events of an input have its visit. -/
theorem one_visit (len : ls.length = files.length) (has : Has ext names rename o files ls) (i : Nat) (a : Eager) (ha : a ∈ eventsOf ls i) : a.1 = visitOf o i := by
  rcases Nat.lt_or_ge i ls.length with h | h
  · exact (has i _ (List.getElem?_eq_getElem (len ▸ h)) h).visit a ha
  · unfold eventsOf at ha; rw [List.getElem?_eq_none h] at ha; cases ha

/-- One thread sorts the events of all inputs. -/
theorem sorted_events (len : ls.length = files.length) (has : Has ext names rename o files ls) {cmp : Eager → Eager → Result Ordering}
    (keyed : ∀ a b, cmp a b = bald_resolve_scan_order.Visit.Insts.CoreCmpOrd.cmp a.1 b.1) {s s' : Slice Eager} (all : s.val = ls.flatten)
    (run : bald_par.sort.stable cmp s = ok s') : s'.val = (inOrder o files.length).flatMap (eventsOf ls) := by
  obtain ⟨out, run', is⟩ := ParLaws.stable_ok (visit_order (key := fun a : Eager => a.1) (l := s.val) fun a _ b _ => keyed a b)
  cases ok_inj (run'.symm.trans run)
  rw [is, all, ← len]
  conv => lhs; rw [all_events (ls := ls), ← List.flatMap_def]
  exact SortBlocks.sort_items (fun i a ha => by rw [one_visit len has i a ha]) _

theorem all_items {α : Type} (d : α) (l : List α) : l = (List.range l.length).map fun i => (l[i]?).getD d := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map]
  rcases Nat.lt_or_ge i l.length with h | h
  · rw [List.getElem?_range h, List.getElem?_eq_getElem h]; simp [h]
  · rw [List.getElem?_eq_none h, List.getElem?_eq_none (by simpa using h)]; rfl

/-- The visit of the first event of a list. -/
def headVisit (v : alloc.vec.Vec Eager) : Visit := match v.val with
  | [] => ⟨0#u32, 0#u32, 0#u32⟩
  | a :: _ => a.1

theorem vec_val {α : Type} {xs : List α} {v : alloc.vec.Vec α} (run : bald_par.vec xs = ok v) : v.val = xs := by
  unfold bald_par.vec at run
  split at run
  · cases ok_inj run; simp
  · simp at run

/-- Several threads sort the inputs that have events, and join them. -/
theorem joined_events (len : ls.length = files.length) (has : Has ext names rename o files ls) {par} {inputs : alloc.vec.Vec (alloc.vec.Vec Eager)} {E : alloc.vec.Vec Eager} (all : inputs.val.map (·.val) = ls)
    (run : bald_resolve_group_growing.eager.in_scan_order par inputs = ok E) : E.val = (inOrder o files.length).flatMap (eventsOf ls) := by
  unfold bald_resolve_group_growing.eager.in_scan_order at run
  rw [alloc.vec.Vec.retain_filter _ _ _ (fun v => !v.val.isEmpty) fun v => by
    show (do let b ← alloc.vec.Vec.is_empty v; ok (decide (¬ b = true), ())) = _
    cases h : v.val <;> simp [alloc.vec.Vec.is_empty, h]] at run
  have run := (Straight.pass rfl _).symm.trans run
  have run := (Straight.pass rfl _).symm.trans run
  obtain ⟨s1, sorts, run⟩ := bound run
  have flat := vec_val run
  let w := fun i : Nat => (inputs.val[i]?).getD (alloc.vec.Vec.new Eager)
  have own (i) : (w i).val = eventsOf ls i := by
    show ((inputs.val[i]?).getD (alloc.vec.Vec.new Eager)).val = (ls[i]?).getD []
    rw [← all, List.getElem?_map (l := inputs.val)]
    cases inputs.val[i]? <;> rfl
  have size : inputs.val.length = files.length := by rw [← len, ← all, List.length_map]
  have kept : inputs.val.filter (fun v => !v.val.isEmpty) = ((List.range files.length).filter fun i => !(eventsOf ls i).isEmpty).map w := by
    conv => lhs; rw [all_items (alloc.vec.Vec.new Eager) inputs.val, size]
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun i _ => by show (!(w i).val.isEmpty) = _; rw [own]
  have first {v : alloc.vec.Vec Eager} (hv : v ∈ inputs.val.filter fun v => !v.val.isEmpty) :
      bald_resolve_group_growing.eager.in_scan_order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2VecTupleVisitEagerNameEventVisit.call_mut () v = ok (headVisit v, ()) := by
    have ne := (List.mem_filter.mp hv).2
    unfold bald_resolve_group_growing.eager.in_scan_order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2VecTupleVisitEagerNameEventVisit.call_mut headVisit
    cases h : v.val with
    | nil => rw [h] at ne; cases ne
    | cons a l =>
      have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Eager) v 0#usize = ok a := by
        rw [alloc.vec.Vec.index_slice_index]
        unfold alloc.vec.Vec.index_usize
        simp [h]
      exact (Straight.pass this _).trans rfl
  have ord := visit_order (key := headVisit) (l := inputs.val.filter fun v => !v.val.isEmpty) (cmp := fun a b => do
      let (x, _) ← bald_resolve_group_growing.eager.in_scan_order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2VecTupleVisitEagerNameEventVisit.call_mut () a
      let (y, _) ← bald_resolve_group_growing.eager.in_scan_order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2VecTupleVisitEagerNameEventVisit.call_mut () b
      bald_resolve_scan_order.Visit.Insts.CoreCmpOrd.cmp x y) fun a ha b hb => (Straight.pass (first ha) _).trans (Straight.pass (first hb) _)
  rw [← Slice.from_val (inputs.val.filter fun v => !v.val.isEmpty) ((List.length_filter_le _ _).trans inputs.property)] at ord
  obtain ⟨out, run', is⟩ := ParLaws.stable_ok ord
  cases ok_inj (run'.symm.trans sorts)
  rw [flat]
  show (s1.val.map (·.val)).flatten = _
  rw [is, Slice.from_val, kept]
  have at_ : ∀ i ∈ (List.range files.length).filter fun i => !(eventsOf ls i).isEmpty, GroupNotes.place (headVisit (w i)) = GroupNotes.place (visitOf o i) := fun i hi => by
    have ne := (List.mem_filter.mp hi).2
    unfold headVisit
    rw [own]
    cases h : eventsOf ls i with
    | nil => rw [h] at ne; cases ne
    | cons a l => exact congrArg _ (one_visit len has i a (h ▸ List.mem_cons_self))
  refine Eq.trans (congrArg (fun l => (l.map (·.val)).flatten) (SortBlocks.sort_map (h := fun v => GroupNotes.place (headVisit v)) at_)) ?_
  rw [List.map_map, ← List.flatMap_def]
  exact (congrArg (fun f => List.flatMap f _) (funext own)).trans (SortBlocks.sort_some (of := eventsOf ls) _)
end

/-- **`collect` gives the events of the inputs in the order in which the scan reads them.** -/
theorem collect_exact {files : Slice T} (static : Static ext files.val) {par} {o : ScanOrder} {E : alloc.vec.Vec Eager}
    (run : bald_resolve_group_growing.eager.collect ext names par files o none rename = ok E) :
    ∃ of : Nat → List Eager, (∀ (i : Nat) f, files.val[i]? = some f → Rows ext names rename (visitOf o i) f (of i)) ∧ E.val = (inOrder o files.val.length).flatMap of := by
  have every : ∀ n, P.Insts.CoreOpsFunctionFnTupleShared0EagerNameBool.call bald_resolve_group_growing.eager.every_name n = ok true := fun _ => rfl
  suffices ∃ ls, ls.length = files.val.length ∧ Has ext names rename o files.val ls ∧ E.val = (inOrder o files.val.length).flatMap (eventsOf ls) by
    obtain ⟨ls, len, has, is⟩ := this
    exact ⟨eventsOf ls, fun i f hf => has i f hf (len ▸ (List.getElem?_eq_some_iff.mp hf).1), is⟩
  unfold bald_resolve_group_growing.eager.collect bald_resolve_group_growing.eager.collect_where bald_resolve_group_growing.eager.collect_where_loop0 bald_resolve_group_growing.eager.collect_where_loop1 at run
  have serial {body : Walk T × alloc.vec.Vec Eager → Result (ControlFlow (Walk T × alloc.vec.Vec Eager) (alloc.vec.Vec Eager))}
      (steps : ∀ it E, body (it, E) = (do
        let (x, it') ← core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it
        match x with
        | none => ok (done E)
        | some (index, file) => do
          let v ← o.read index
          let E' ← bald_resolve_group_growing.eager.file_events ext names P.Insts.CoreOpsFunctionFnTupleShared0EagerNameBool par file v (none, rename, bald_resolve_group_growing.eager.every_name) E
          ok (cont (it', E')))) {cmp : Eager → Eager → Result Ordering} (keyed : ∀ a b, cmp a b = bald_resolve_scan_order.Visit.Insts.CoreCmpOrd.cmp a.1 b.1)
      {events : alloc.vec.Vec Eager} {s : Slice Eager} (looped : loop body (⟨⟨files, 0⟩, 0#usize⟩, alloc.vec.Vec.new Eager) = ok events)
      (sorts : bald_par.sort.stable cmp events.slice = ok s) (at_end : s.val = E.val) :
      ∃ ls, ls.length = files.val.length ∧ Has ext names rename o files.val ls ∧ E.val = (inOrder o files.val.length).flatMap (eventsOf ls) := by
    obtain ⟨ls, len, has, flat⟩ := serial_rows every static steps looped
    exact ⟨ls, len, has, at_end ▸ sorted_events len has keyed flat sorts⟩
  have same0 (it : Walk T) (E : alloc.vec.Vec Eager) : bald_resolve_group_growing.eager.collect_where_loop0.body ext names P.Insts.CoreOpsFunctionFnTupleShared0EagerNameBool par o none rename bald_resolve_group_growing.eager.every_name it E = (do
        let (x, it') ← core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it
        match x with
        | none => ok (done E)
        | some (index, file) => do
          let v ← o.read index
          let E' ← bald_resolve_group_growing.eager.file_events ext names P.Insts.CoreOpsFunctionFnTupleShared0EagerNameBool par file v (none, rename, bald_resolve_group_growing.eager.every_name) E
          ok (cont (it', E'))) := by
    unfold bald_resolve_group_growing.eager.collect_where_loop0.body
    congr 1
    funext ⟨x, _⟩
    rcases x with _ | ⟨_, _⟩ <;> rfl
  have same1 (it : Walk T) (E : alloc.vec.Vec Eager) : bald_resolve_group_growing.eager.collect_where_loop1.body ext names P.Insts.CoreOpsFunctionFnTupleShared0EagerNameBool par o none rename bald_resolve_group_growing.eager.every_name it E = (do
        let (x, it') ← core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it
        match x with
        | none => ok (done E)
        | some (index, file) => do
          let v ← o.read index
          let E' ← bald_resolve_group_growing.eager.file_events ext names P.Insts.CoreOpsFunctionFnTupleShared0EagerNameBool par file v (none, rename, bald_resolve_group_growing.eager.every_name) E
          ok (cont (it', E'))) := by
    unfold bald_resolve_group_growing.eager.collect_where_loop1.body
    congr 1
    funext ⟨x, _⟩
    rcases x with _ | ⟨_, _⟩ <;> rfl
  by_cases many : Slice.len files > 1#usize
  · have run := (ite_eq_left many).symm.trans run
    obtain ⟨threads, _, run⟩ := bound run
    by_cases more : threads > 1#usize
    · have run := (ite_eq_left more).symm.trans run
      obtain ⟨inputs, each, run⟩ := bound run
      obtain ⟨size, has⟩ := files_exact every static each
      exact ⟨_, by rw [List.length_map]; exact size, has, joined_events (by rw [List.length_map]; exact size) has rfl run⟩
    · have run := (ite_eq_right more).symm.trans run
      have run := (Straight.pass rfl _).symm.trans run
      have run := (Straight.pass rfl _).symm.trans run
      obtain ⟨events, looped, run⟩ := bound run
      have run := (Straight.pass rfl _).symm.trans run
      obtain ⟨s, sorts, run⟩ := bound run
      cases ok_inj run
      refine serial same0 ?_ looped sorts rfl
      exact fun _ _ => (Straight.pass rfl _).trans (Straight.pass rfl _)
  · have run := (ite_eq_right many).symm.trans run
    have run := (Straight.pass rfl _).symm.trans run
    have run := (Straight.pass rfl _).symm.trans run
    obtain ⟨events, looped, run⟩ := bound run
    have run := (Straight.pass rfl _).symm.trans run
    obtain ⟨s, sorts, run⟩ := bound run
    cases ok_inj run
    refine serial same1 ?_ looped sorts rfl
    exact fun _ _ => (Straight.pass rfl _).trans (Straight.pass rfl _)
#print axioms collect_exact
end EagerList
