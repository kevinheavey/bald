import ScanWitnessEnd
import LoadedMembers

/-! The same link for `members_exact`, the drain in the order of the queue. Every assumption of the theorem holds, and it says that the
second member is loaded and the first is not. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Defn Demand Served Offers Provides Shelf Place Lazy demands)
namespace ScanWitness
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open DrainRun DrainStep AppendRows SettleRun SegmentClaims DrainLoop LoadedMembers

abbrev Drained := SettleRun.State (σ := Unit)

/-- The only reference is that of the named file, and no input in a group defines a name after its first provider. -/
def Asks (_ : SeedNeeds.Table) (s : Drained) (u : List (Option Std.Usize)) : Prop :=
  (∀ q ∈ s.queue.val, q = ask) ∧ (∀ x ∈ u, x = some 0#usize) ∧ s.chosen.group_shadows.entries = []

theorem hard_member {i : Nat} {o : Object} (h : archives.member i = some o) : hard o = [] := by
  rcases members_ h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hard_other
  · exact hard_giver

/-- No member asks for a name. -/
theorem no_references {t : SeedNeeds.Table} {c : Chosen} {why : Bool} {i : Std.Usize} {fl : Slice Bool} {r : Row} {n : Std.Usize}
    {queue queue' : alloc.vec.Vec SeedNeeds.Entry} {cs cs' : Causes} {res} (there : members.call () i = ok (some r)) (shadow : c.group_shadows.entries = [])
    (len : n = core.cmp.impls.OrdUsize.min r.1.len r.2.2.len)
    (run : bald_resolve_extract_symbols.append_rows false names ServeStep.range t c r { start := 0#usize, «end» := n } () why i fl queue cs = ok (res, cs', queue')) :
    queue'.val = queue.val := by
  obtain ⟨o, ho⟩ := (inputs (used := fun _ => True)).just _ _ there
  obtain ⟨r', ds, hr, thin, reads⟩ := (inputs (used := fun _ => True)).rows _ _ ho
  rw [hard_member ho] at thin; cases thin
  cases Option.some.inj (AppendRows.ok_inj (hr.symm.trans there))
  have size : n.val = min r.1.val.length r.2.2.val.length := by
    subst len
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> simp_all [Slice.len]; omega
  obtain ⟨rs, gives_, rows_⟩ := ClaimRows.range_gives n (min r.1.val.length r.2.2.val.length) 0#usize (by rw [size]; simp)
  obtain ⟨_, _, qs, e, all, adds⟩ := rows_exact names ServeStep.range (own := fun _ => none) gives_ (by rw [hard_member ho]; exact reads none rfl rs (rows_.trans List.range_eq_range'.symm))
    (fun _ _ _ _ => PickNotes.unshadowed shadow) (fun d hd => by rw [hard_member ho] at hd; cases hd) (fun _ _ _ _ _ _ _ h => by cases h) run
  rw [hard_member ho] at adds
  cases adds
  cases e
  simpa using all

theorem no_finds {t : SeedNeeds.Table} {c : Chosen} {why : Bool} {fl : Slice Bool} {i : Std.Usize} {es} (shadow : c.group_shadows.entries = [])
    (h : Finds members names () () why t c fl i es) : es = [] := by
  obtain ⟨o, there, what⟩ := h
  cases o with
  | none => exact what
  | some r =>
    obtain ⟨_, entries, n, len, run, rfl⟩ := what
    exact (no_references there shadow len run).trans (by simp [alloc.vec.Vec.new])

theorem keep_none {t : SeedNeeds.Table} {found : List (List SeedNeeds.Entry)} : ∀ {ess : List (List SeedNeeds.Entry)} {done is : List Std.Usize}, (∀ es ∈ ess, es = []) →
    ∀ es ∈ keep members () t found done is ess, es = [] := by
  intro ess
  induction ess with
  | nil => intro done is _ es h; cases is <;> simp [keep] at h
  | cons x xs ih =>
    intro done is all es h
    cases is with
    | nil => simp [keep] at h
    | cons i is =>
      simp only [keep, List.mem_cons] at h
      rcases h with rfl | h
      · rw [all x (by simp)]; rfl
      · exact ih (fun e m => all e (by simp [m])) es h

theorem flat_none {T : Type} {xss : List (List T)} (h : ∀ xs ∈ xss, xs = []) : xss.flatten = [] := by
  rw [List.flatten_eq_nil_iff]; exact h

theorem asks_step {why : Bool} {t t' : SeedNeeds.Table} {s s' : Drained} {u new} (v : Asks t s u) (step : Step members names () () why raise t s t' s' new) :
    Asks t' s' (u ++ new) := by
  obtain ⟨own, users, shadow⟩ := v
  have after : s'.chosen.group_shadows.entries = [] := by rw [(DrainKeeps.step_kept members names () () why raise step).2]; exact shadow
  suffices s'.queue.val = s.queue.val ∧ new = [] by
    refine ⟨by rw [this.1]; exact own, by rw [this.2, List.append_nil]; exact users, after⟩
  cases step with
  | idle => exact ⟨rfl, rfl⟩
  | refuse => exact ⟨rfl, rfl⟩
  | @load _ _ admitted later chosen' causes' queue' flags' h i here flat next want admits takes raised still =>
    have same : queue'.val = s.queue.val := by
      rcases takes.what with ⟨_, _, e, _⟩ | ⟨r, there, marks, noted, cause, before, claimed, up, note, reason, claim, _, rest⟩
      · rw [e]
      cases up with
      | Err _ => obtain ⟨_, h⟩ := rest; cases h
      | Ok _ =>
        obtain ⟨_, n, _, len, e, run, _⟩ := rest
        exact no_references there after len run
    exact ⟨same, by rw [same]; simp⟩
  | @batch _ _ causes' claimed added h chosen' queue' flags' b raised =>
    obtain ⟨found, finds, eq⟩ := b.finds
    have none_ : ∀ es ∈ found, es = [] := by
      intro es mem
      obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp mem
      have := List.forall₂_iff_get.mp finds
      exact e ▸ no_finds after (this.2 n (by rw [this.1]; exact hn) hn)
    have added_ : ∀ es ∈ added, es = [] := by rw [eq]; exact keep_none none_
    refine ⟨by rw [b.grows, flat_none added_, List.append_nil], flat_none fun xs mem => ?_⟩
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp mem
    rw [← e, List.getElem_zipWith, added_ _ (List.getElem_mem _)]; rfl

/-- The archive comes after the named file. -/
theorem ahead {i : Nat} {o p : Object} (_ : archives.member i = some o) (_ : archives.file (0#usize : Std.Usize).val = some p) : ¬Back archives o p := by
  rintro ⟨x, y, hx, hy, back⟩
  have low (o : Object) : (place o).unit = 0 := by unfold place; split <;> [rfl; split <;> rfl]
  rw [seated.back (built 0#u8 0#u8) hx hy, low, low] at back
  exact absurd (AppendRows.ok_inj back) (by decide)

theorem drain_calm {why : Bool} : DrainLoop.Calm members names () () why raise archives Asks where
  step := asks_step
  onward v q i j o p here want from_ there_ named := by
    cases v.2.1 _ (List.mem_of_getElem? from_)
    exact ahead there_ named
  quiet _ _ _ q i o _ _ there d md := by rw [hard_member there] at md; cases md
  shared v q here _ late := by rw [v.1 q (List.mem_of_getElem? here)] at late; cases late
  segment v _ := {
    onward := fun off i j o p _ from_ there_ named => by
      cases v.2.1 _ (List.mem_of_mem_drop (List.mem_of_getElem? from_))
      exact ahead there_ named
    quiet := fun _ _ _ o _ there d md => by rw [hard_member there] at md; cases md }

theorem world : SegmentServe.World (σ := Unit) members () raise archives units place where
  seated := seated
  base := built _ _
  free := rfl
  distinct := distinct
  once k e h := (plain_entry h).2
  plain := (inputs (used := fun _ => True)).plain
  defs := (inputs (used := fun _ => True)).defs
  raises := (inputs (used := fun _ => True)).raises
  rows i o ho := by
    obtain ⟨r, ds, hr, thin, reads⟩ := (inputs (used := fun _ => True)).rows i o ho
    have none_ := hard_member ho
    rw [none_] at thin; cases thin
    refine ⟨r, hr, fun t _ rs ks _ _ k e u he many => ?_, by rw [none_]; exact reads none rfl⟩
    rw [(plain_entry he).1] at many; cases many

/-! The run: one step loads the second member. -/

def drained : Chosen := { chosen with order := .Speculative }
def one : core.ops.range.Range Std.Usize := { start := 0#usize, «end» := 1#usize }
def over : core.ops.range.Range Std.Usize := { start := 1#usize, «end» := 1#usize }

theorem range_first : ServeStep.range.next one = ok (some 0#usize, over) := by
  obtain ⟨⟨a, b⟩, run, rfl, v, e⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec one (show (0 : Nat) < 1 by decide))
  have : b = over := by
    obtain ⟨x, y⟩ := b
    have hx : x = 1#usize := UScalar.eq_of_val_eq v
    have hy : y = 1#usize := e
    rw [hx, hy]; rfl
  exact this ▸ run

theorem range_last : ServeStep.range.next over = ok (none, over) := by
  show core.iter.range.IteratorRange.next core.iter.range.StepUsize over = _
  simp [core.iter.range.IteratorRange.next, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, over]

/-- Its name is in one archive, so the member claims nothing. -/
theorem claims_nothing (c : Chosen) (t : SeedNeeds.Table) (i : Std.Usize) :
    bald_resolve_extract_chosen.Chosen.claim_multi_names c t ask i (row 4#usize) = ok c := by
  have pick : bald_resolve_extract_chosen.Chosen.scan_pick t ask i = ok false := by
    unfold bald_resolve_extract_chosen.Chosen.scan_pick
    exact (Straight.pass (single 4#usize (.inl rfl) (by decide)).2.1 _).trans rfl
  have none_ : bald_resolve_extract_chosen.Chosen.multi_names_at (σ := Unit) t (row 4#usize) 0#usize = ok (Array.make 2#usize [none, none]) := by
    unfold bald_resolve_extract_chosen.Chosen.multi_names_at
    refine (Straight.pass (x := .StrongDef spelt) (by simp [Slice.index_usize]) _).trans ?_
    refine (Straight.pass (x := false) rfl _).trans ?_
    refine (Straight.pass (x := true) rfl _).trans ?_
    refine (Straight.pass (x := some (some (nameRef 4#usize))) (by simp [core.slice.Slice.get]) _).trans ?_
    refine (Straight.pass (x := none) ?_ _).trans ?_
    · unfold bald_resolve_extract_chosen.Chosen.multi_names_at.closure.Insts.CoreOpsFunctionFnTupleEntryRefOptionPairUsizeU8.call
      refine (Straight.pass (single 4#usize (.inl rfl) (by decide)).2.1 _).trans ?_
      exact (Straight.pass (x := false) rfl _).trans rfl
    · refine (Straight.pass (x := none) rfl _).trans ?_
      exact (Straight.pass (x := none) rfl _).trans rfl
  unfold bald_resolve_extract_chosen.Chosen.claim_multi_names
  refine (Straight.pass (x := t.order) rfl _).trans ?_
  refine (Straight.pass pick _).trans ?_
  refine (Straight.pass (x := bald_resolve_extract_chosen.Claim.Lld) rfl _).trans ?_
  refine (Straight.pass (x := 1#usize) ?_ _).trans ?_
  · refine congrArg ok (UScalar.eq_of_val_eq ?_)
    simp [core.cmp.impls.OrdUsize.min]
  refine (Straight.pass (x := ClaimRows.fields c) ?_ _).trans rfl
  unfold bald_resolve_extract_chosen.Chosen.claim_multi_names_loop
  rw [unroll_loop]
  refine (Straight.pass (x := ControlFlow.cont (over, ClaimRows.fields c)) ?_ _).trans ?_
  · unfold bald_resolve_extract_chosen.Chosen.claim_multi_names_loop.body
    refine (Straight.pass range_first _).trans ?_
    refine (Straight.pass none_ _).trans ?_
    refine (Straight.pass (x := none) rfl _).trans ?_
    refine (Straight.pass (x := none) rfl _).trans ?_
    exact (Straight.pass (x := ClaimRows.fields c) rfl _).trans rfl
  · show loop _ _ = _
    rw [unroll_loop]
    refine (Straight.pass (x := ControlFlow.done (ClaimRows.fields c)) ?_ _).trans rfl
    unfold bald_resolve_extract_chosen.Chosen.claim_multi_names_loop.body
    exact (Straight.pass range_last _).trans rfl

theorem adds_nothing (t : SeedNeeds.Table) (c : Chosen) (why : Bool) (i : Std.Usize) (fl : Slice Bool) (queue : alloc.vec.Vec SeedNeeds.Entry) (cs : AppendRows.Causes) :
    bald_resolve_extract_symbols.append_rows false names ServeStep.range t c (row 4#usize) one () why i fl queue cs = ok (.Ok (), cs, queue) := by
  unfold bald_resolve_extract_symbols.append_rows
  refine (Straight.pass (r := bald_input_types.FileId.from_usize_unchecked i) (x := 0#u32) rfl _).trans ?_
  unfold bald_resolve_extract_symbols.append_rows_loop
  rw [unroll_loop]
  refine (Straight.pass (x := ControlFlow.cont (over, queue, cs)) ?_ _).trans ?_
  · unfold bald_resolve_extract_symbols.append_rows_loop.body
    refine (Straight.pass range_first _).trans ?_
    refine (Straight.pass (x := .StrongDef spelt) (by simp [Slice.index_usize]) _).trans ?_
    refine (Straight.pass (x := some (nameRef 4#usize)) (by simp [Slice.index_usize]) _).trans ?_
    rfl
  · show loop _ _ = _
    rw [unroll_loop]
    refine (Straight.pass (x := ControlFlow.done (.Ok (), cs, queue)) ?_ _).trans rfl
    unfold bald_resolve_extract_symbols.append_rows_loop.body
    exact (Straight.pass range_last _).trans rfl

theorem admits_drained (i : Std.Usize) : bald_resolve_extract_chosen.Chosen.admits drained (table 0#u8 0#u8) ask i = ok (true, drained) := by
  unfold bald_resolve_extract_chosen.Chosen.admits
  refine (Straight.pass (x := order) rfl _).trans ?_
  refine (Straight.pass (single 4#usize (.inl rfl) (by decide)).2.2.1 _).trans ?_
  refine (Straight.pass rfl _).trans ?_
  exact (Straight.pass (single 4#usize (.inl rfl) (by decide)).2.1 _).trans rfl

def begun : Drained := ⟨0#usize, drained, vec [ask], causes, flags false false⟩

theorem drains (why : Bool) : Ran (σ := Unit) members names () () why raise (table 0#u8 0#u8) begun [] (table 3#u8 0#u8) (flags false true) := by
  obtain ⟨i, ei, want⟩ := wants
  have own : (vec [ask]).val = [ask] := by simp [vec]
  let ended : Drained := ⟨1#usize, drained, vec [ask], causes, flags false true⟩
  have there : members.call () i = ok (some (row 4#usize)) := by show ok (rowOf i) = _; rw [rowOf, ite_eq_right (by omega), ite_eq_left ei]
  have takes_ : ServeStep.Takes (σ := Unit) members names (table 0#u8 0#u8) (table 3#u8 0#u8) () () why ask i (vec [ask]) causes 0#usize (flags false false) drained (.Ok (some i))
      drained causes (vec [ask]) (flags false true) := {
    inside := by simp [flags, ei]
    flag := by simp [flags, ei]
    what := by
      refine .inr ⟨row 4#usize, there, none, drained, some (spelt, bald_resolve_extract_types.WhyReferrer.File (0#u32)), drained, drained, .Ok (), ?_, ?_, claims_nothing _ _ _, rfl,
        (), 1#usize, .Ok (), ?_, rfl, adds_nothing _ _ _ _ _ _ _, rfl⟩
      · unfold bald_resolve_extract_chosen.Chosen.note_lld_pick
        exact (Straight.pass (x := false) rfl _).trans rfl
      · have cause : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice ((Slice Std.U8) × bald_resolve_extract_types.WhyReferrer))
            causes.deref 0#usize = ok (some (spelt, .File 0#u32)) := by
          simp [causes, vec, alloc.vec.Vec.deref, core.slice.Slice.get]
        unfold bald_resolve_extract_chosen.reasons.Chosen.extraction_cause
        refine (Straight.pass cause _).trans ?_
        exact (Straight.pass (x := some (spelt, bald_resolve_extract_types.WhyReferrer.File (0#u32))) rfl _).trans rfl
      · refine UScalar.eq_of_val_eq ?_
        have a : (row 4#usize).1.len.val = 1 := by simp [row]
        have b : (row 4#usize).2.2.len.val = 1 := by simp [row]
        simp only [core.cmp.impls.OrdUsize.min]
        split
        · exact b.symm
        · exact a.symm }
  refine ⟨_, ended, ended, .cons (.load (h := 1#usize) (q := ask) (i := i) (admitted := drained) (by simp [begun, vec]) rfl rfl want (admits_drained i) takes_ ?_ ?_) .nil,
    by simp [ended, vec], .nil, rfl, rfl⟩
  · intro r hr
    rcases rows_ hr with ⟨e, _⟩ | ⟨_, rfl⟩
    · omega
    · exact raises
  · intro h; rw [there] at h; cases AppendRows.ok_inj h

theorem no_late {V : SeedNeeds.Table → Drained → List (Option Std.Usize) → Prop} : Waits V [] where
  push _ h := by cases h
  shared _ h := by cases h

/-- The one member with the name. -/
theorem gives_slot : DrainRun.chosen archives slot.user slot.demand = giver := by
  obtain ⟨m, o, _, ho, has, is, _⟩ := (built 0#u8 0#u8).once seated (fun _ _ h => (plain_entry h).2) (d := slot.demand) (i := 0#usize) (p := ScanWitness.user) (e := nameRef 4#usize) rfl rfl
  rw [show slot.user = ScanWitness.user from rfl, is]
  rcases members_ ho with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact absurd ((provides _).1.mp has) (by decide)
  · rfl

/-- **The assumptions of `members_exact` hold together**, and it says which members the reference linker loads. -/
theorem drains_loads {linked : List Object} (reference : LinkResolve.Links [] units linked) {i : Nat} {o : Object} (here : archives.member i = some o) :
    o ∈ linked ↔ (flags false true).val[i]? = some true := by
  refine members_exact members names () () false raise world drain_calm (start := []) (late := []) (slots := [slot]) (reg := [user]) (u := [some 0#usize]) no_late ?_ (drains false) ?_ no_provider rfl starts_at rfl
    ?_ (fun _ h => by cases h) ?_ ?_ reference here
  · exact ⟨fun q h => by simpa [begun, vec] using h, by simp, rfl⟩
  · exact fun xs h => command xs h
  · refine ⟨by simp [begun, vec], by simp [begun, vec, slot], ?_, by simp⟩
    refine .cons ⟨⟨.inr ⟨0#usize, rfl⟩, rfl, rfl, rfl, .inl rfl, ⟨rfl, rfl⟩, ⟨mem 3#u32, rfl, ?_⟩, fun h => by cases h⟩, ?_, ?_⟩ .nil
    · rw [gives_slot]; rfl
    · rw [gives_slot]; exact (provides _).2.mpr rfl
    · rfl
  · intro q mem
    simp only [List.map_nil, List.append_nil, List.mem_singleton] at mem
    subst mem
    exact ⟨seed.user, seed.ask, seed.hard, fun ⟨o, ho, x, hx, _⟩ => by cases List.mem_singleton.mp ho; cases hx⟩
  · intro p mp d md _ _ _
    simp only [List.mem_singleton] at mp
    subst mp
    have e : demands .gnu [ScanWitness.user] = [slot.demand] := by decide +kernel
    rw [e] at md
    exact ⟨slot, by simp, rfl, (List.mem_singleton.mp md).symm⟩
#print axioms drains_loads
end ScanWitness
