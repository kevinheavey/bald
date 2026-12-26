import DriverLastHint
import DriverRouteEvidence

/-! Recover the data still present in the replay of a successful direct
link. Agreement alone only constrains fields *if* they are present.
The policy is checked on any successful first assignment, without
assuming assignment, a terminal hint or even the absence of retries. -/
namespace LinkReference.Equivalence.DriverRouteLast
open LinkRoutes LinkSchedule DriverRouteEvidence
open CoreLink (Files)

variable {i : Between} {c : Calls i.types} {mix : Nat → List Stores → ByteArray}
  {files : Files} {args : List String} {s u : State i.types} {xs : List (Atom Call)}

/-- In the absence of a reset, settlement retains the entire dependency
chain back to scan. Each arrow records a prerequisite read by act. -/
structure Retained (c : Calls i.types) (s : State i.types) : Prop where
  hint : s.hints = c.first
  assigned : s.settled.isSome → s.addresses.isSome
  framed : s.addresses.isSome → s.frames.isSome
  shaped : s.frames.isSome → s.shape.isSome
  scanned : s.shape.isSome → s.slots.isSome

set_option maxHeartbeats 1000000 in
private theorem retain {call : Call} (old : Retained c s) (keep : call ≠ .again)
    (step : act c mix files args s call = some (some u)) : Retained c u := by
  cases call <;> try contradiction
  all_goals
    simp only [act,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.exists] at step
    repeat obtain ⟨_,step⟩ := step
    try exact old
  all_goals
    obtain ⟨hint,assigned,framed,shaped,scanned⟩ := old
    constructor <;> first
      | assumption
      | intro; rfl
      | intro; apply Option.isSome_iff_exists.mpr; exact ⟨_,by assumption⟩

variable {p : LinkRoutes.Program i.types}

/-- Rule out the reset at its call site, including a reset that would
replace the hint by an equal value. -/
theorem retain_trace (faith : Faithful c files args) (threads : Threads mix)
    (selected : Stage.inputs c files args = some p)
    (policy : DriverLastHint.Policy c p)
    (ordinary : ∀ a, Stage.addresses c p c.first = some a →
      DriverLastHint.Ordinary policy.setting (policy.report a))
    (run : Does c mix files args s xs u) (ok : Agrees c files args s) (old : Retained c s) :
    .call .again true ∉ xs ∧ Retained c u := by
  induction run with
  | nil => exact ⟨by simp,old⟩
  | failed _ _ ih | foreign _ ih =>
    obtain ⟨no,h⟩ := ih ok old
    exact ⟨by simp [no],h⟩
  | @returned s t e call rest step _ ih =>
    have keep : call ≠ .again := by
      rintro rfl
      simp only [act,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.exists] at step
      obtain ⟨x,ys,cmd,us,objs,b,binding,a,addr,_,more,_⟩ := step
      obtain ⟨x',us',b'⟩ := parts (ok.below.command _ cmd) (ok.below.objects _ objs)
        (ok.below.binding _ binding) selected
      have assigned : Ideal.addresses c files args s.hints = some a := ok.below.addresses _ addr
      rw [addresses_eq selected,old.hint] at assigned
      rw [← x',← us',← b',old.hint,policy.rule,(ordinary a assigned).stop] at more
      contradiction
    obtain ⟨no,h⟩ := ih (act_agrees faith threads ok step) (retain old keep step)
    exact ⟨by simp [Ne.symm keep,no],h⟩

/-- Success of the outer link contract forces both gates, independently
of which legal interleaving or direct preparation word was replayed. -/
theorem gates {inv j l other}
    (facts : CommandFacts inv files args j l) (layout : Ordinary j l)
    (accounts : Accounts (∃ sel, AsksSystemFor inv files args sel) other)
    (schedule : Returns (route other (next l)) .link true xs)
    (played : replay c mix files args xs (start c) = some s) :
    s.checked = some () ∧ s.out.isSome := by
  rw [settled facts layout] at schedule
  obtain ⟨n,run⟩ := schedule
  have valid : Returns table .link true xs := ⟨n,(lift (accounts_route accounts) run).1⟩
  obtain ⟨e,follow,gives⟩ := (ordered order _ _ _ valid).2 0 (by decide)
  have holds := does_holds (replay_sound played) follow (by intro d h; simp at h)
  have bit := sub_bits.mp (gives rfl)
  have checked : s.checked.isSome := holds .undefined (bit _ (by decide))
  obtain ⟨u,h⟩ := Option.isSome_iff_exists.mp checked
  exact ⟨h,holds .identify (bit _ (by decide))⟩

/-- Values in the final driver state, before any interpretation by the
claim. The frame value is retained too, even if sections is not injective. -/
structure Exact (c : Calls i.types) (s : State i.types) (p : LinkRoutes.Program i.types)
    (t : i.Slots) (f : i.Shape) (a : i.Addresses) : Prop where
  hint : s.hints = c.first
  slots : s.slots = some t
  frames : s.frames = some f
  addresses : s.addresses = some a
  firstSlots : LinkRoutes.Stage.slots c p c.first = some t
  firstFrames : Stage.frames c p c.first = some f
  firstAddresses : Stage.addresses c p c.first = some a
  scan : (driven c).scan p = some t
  place : (driven c).place p t = some (c.sections f,a)

theorem recovered {inv j l other}
    (facts : CommandFacts inv files args j l) (layout : Ordinary j l)
    (accounts : Accounts (∃ sel, AsksSystemFor inv files args sel) other)
    (schedule : Returns (route other (next l)) .link true xs)
    (played : replay c mix files args xs (start c) = some s)
    (faith : Faithful c files args) (threads : Threads mix)
    (policies : ∀ p, Stage.inputs c files args = some p → DriverLastHint.Policy c p)
    (ordinary : ∀ p hp a, Stage.addresses c p c.first = some a →
      DriverLastHint.Ordinary (policies p hp).setting ((policies p hp).report a)) :
    .call .again true ∉ xs ∧
      ∃ p t f a, (driven c).select files args = some p ∧ Exact c s p t f a := by
  obtain ⟨checked,out⟩ := gates facts layout accounts schedule played
  have run := replay_sound played
  have ok := (does_agrees faith threads run start_agrees).1
  have defined : Ideal.checked c files args = some () := ok.below.checked _ checked
  simp only [Ideal.checked,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at defined
  obtain ⟨x,ys,cmd,us,objs,b,binding,live,kept,defined⟩ := defined
  have selected := program cmd objs binding kept
  obtain ⟨no,h⟩ := retain_trace faith threads selected (policies _ selected)
    (ordinary _ selected) run start_agrees ⟨rfl,nofun,nofun,nofun,nofun⟩
  have done : s.settled.isSome := by
    cases e : s.settled with
    | none => rw [(ok.begun e).2.2.2.2.2.2] at out; contradiction
    | some => rfl
  have addr := h.assigned done
  have frame := h.framed addr
  obtain ⟨t,st⟩ := Option.isSome_iff_exists.mp (h.scanned (h.shaped frame))
  obtain ⟨f,sf⟩ := Option.isSome_iff_exists.mp frame
  obtain ⟨a,sa⟩ := Option.isSome_iff_exists.mp addr
  have slots : Ideal.slots c files args s.hints = some t := ok.below.slots _ st
  have frames : Ideal.frames c files args s.hints = some f := ok.below.frames _ sf
  have assigned : Ideal.addresses c files args s.hints = some a := ok.below.addresses _ sa
  rw [slots_eq selected,h.hint] at slots
  rw [frames_eq selected,h.hint] at frames
  rw [addresses_eq selected,h.hint] at assigned
  obtain ⟨t',f',ht,hf,scan,place,_⟩ := DriverLastHint.results (policies _ selected)
    (ordinary _ selected _ assigned) assigned
  cases Option.some.inj (ht.symm.trans slots)
  cases Option.some.inj (hf.symm.trans frames)
  refine ⟨no,_,_,_,_,selected,h.hint,st,sf,sa,slots,frames,assigned,?_,place _⟩
  rw [scan]
  change (c.undefined x us b live).map _ = _
  rw [defined]
  rfl

/-- The two semantic obligations left to selection and scan concern the
same program and slots recovered from the replay. -/
theorem Exact.ready {t f a} (h : Exact c s p t f a)
    {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}
    {sel extra kept} (chosen : Chose m files args sel extra kept p)
    (enough : (m.slots t).Enough (sel.grown extra) (m.changes p) kept) :
    LinkReference.Equivalence.Ready (driven c) m files args sel extra kept p t (c.sections f,a) :=
  ⟨chosen,h.scan,enough,h.place⟩

/-- Conversely, a writer using any Ready proof for this program must
receive exactly the replayed values. No injectivity of count, sizes or
sections, and no dependence of driven.place on its slot argument, is needed. -/
theorem Exact.matches_ready {t f a} (h : Exact c s p t f a)
    {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}
    {sel extra kept t' l}
    (ready : LinkReference.Equivalence.Ready (driven c) m files args sel extra kept p t' l) :
    s.slots = some t' ∧ s.frames.map c.sections = some l.1 ∧ s.addresses = some l.2 := by
  cases Option.some.inj (ready.scanned.symm.trans h.scan)
  cases Option.some.inj (ready.placed.symm.trans h.place)
  exact ⟨h.slots,by rw [h.frames]; rfl,h.addresses⟩

#print axioms retain_trace
#print axioms gates
#print axioms recovered
#print axioms Exact.ready
#print axioms Exact.matches_ready
end LinkReference.Equivalence.DriverRouteLast
