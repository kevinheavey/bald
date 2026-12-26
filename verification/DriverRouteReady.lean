import DriverRouteFreshExecution
import DriverRouteLast

namespace LinkReference.Equivalence.DriverRouteReady
open LinkRoutes LinkSchedule DriverRouteEvidence DriverRouteFresh DriverRouteLast
open DriverFreshExits (argv Fresh Pool)
open CoreLink (Files)
open SystemLink.Meaning (Selection)

/-- Keep only locally clean paths. The original table still permits
foreign errors on unused paths, including before prepare_loaded. -/
def clean (other : Words) : Words :=
  fun f => (other f).filter fun w => !w.events.contains .foreign

theorem accounted (positive : Prop) : Accounts positive (clean (guarded clear)) := by
  intro f w mem
  simp [clean] at mem
  exact ⟨(included f w mem.1).1,fun _ => mem.2⟩

/-- Restrict the derivation itself, preserving the depth, nested calls,
rounds and interleaving. Neither arm of a fork can hide a foreign atom. -/
theorem restrict {other : Words} {n f r xs}
    (run : Within (route other .settled) n f r xs) (ok : Atom.foreign ∉ xs) :
    Within (route (clean other) .settled) n f r xs := by
  let src := route other .settled
  let dst := route (clean other) .settled
  induction n generalizing f r xs with
  | zero => exact False.elim run
  | succ n ih =>
    obtain ⟨w,mem,result,steps⟩ := run
    have rounds : ∀ {g b ys}, Rounds (Within src n g) b ys → Atom.foreign ∉ ys →
        Rounds (Within dst n g) b ys := by
      intro g b ys loop
      induction loop with
      | done => exact fun _ => .done
      | failed sub => exact fun h => .failed (ih sub h)
      | next sub _ more =>
        intro h
        simp only [List.mem_append,not_or] at h
        exact .next (ih sub h.1) (more h.2)
    have go : ∀ {es ys}, Runs (Within src n) es ys → Atom.foreign ∉ ys →
        Event.foreign ∉ es ∧ Runs (Within dst n) es ys := by
      intro es ys events
      induction events with
      | nil => exact fun _ => ⟨by simp,.nil⟩
      | foreign => exact fun h => (h (by simp)).elim
      | call fits _ rest =>
        intro h
        obtain ⟨absent,tail⟩ := rest (fun m => h (.tail _ m))
        exact ⟨by simp [absent],.call fits tail⟩
      | enter fits sub _ rest =>
        intro h
        simp only [List.mem_append,not_or] at h
        obtain ⟨absent,tail⟩ := rest h.2
        exact ⟨by simp [absent],.enter fits (ih sub h.1) tail⟩
      | fork x y left right mix _ rest =>
        intro h
        simp only [List.mem_append,interleave_mem mix,not_or] at h
        obtain ⟨absent,tail⟩ := rest h.2
        exact ⟨by simp [absent],.fork x y (ih left h.1.1) (ih right h.1.2) mix tail⟩
      | loop fits sub _ rest =>
        intro h
        simp only [List.mem_append,not_or] at h
        obtain ⟨absent,tail⟩ := rest h.2
        exact ⟨by simp [absent],.loop fits (rounds sub h.1) tail⟩
    obtain ⟨absent,kept⟩ := go steps ok
    refine ⟨w,?_,result,kept⟩
    have filtered : ∀ g, w ∈ other g → w ∈ clean other g := by
      intro g h
      simp [clean,h,absent]
    cases f <;> first | exact mem | exact filtered _ mem

variable {i : Between} {c : Calls i.types} {mix : Nat → List Stores → ByteArray}
  {fs : Files} {s u : State i.types} {xs : List (Atom Call)}

/-- The undefined check reads all four components. Later updates can
replace them only with present values. Agreement pins down which ones. -/
private def Present (s : State i.types) : Prop :=
  s.checked.isSome → s.command.isSome ∧ s.objects.isSome ∧ s.binding.isSome ∧ s.live.isSome

set_option maxHeartbeats 1000000 in
private theorem preserve {call : Call} (old : Present s)
    (step : act c mix fs argv s call = some (some u)) : Present u := by
  cases call
  all_goals
    simp only [act,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.exists] at step
    repeat obtain ⟨_,step⟩ := step
    try exact old
  case undefined =>
    intro _
    refine ⟨?_,?_,?_,?_⟩ <;> apply Option.isSome_iff_exists.mpr <;> exact ⟨_,by assumption⟩
  all_goals
    intro checked
    obtain ⟨h₁,h₂,h₃,h₄⟩ := old checked
    exact ⟨by first | rfl | assumption,by first | rfl | assumption,
      by first | rfl | assumption,by first | rfl | assumption⟩

def retained (s : State i.types) : Option (LinkRoutes.Program i.types) := do
  return ⟨(← s.command).1,← s.objects,← s.binding,← s.live⟩

theorem retained_eq {p : LinkRoutes.Program i.types}
    (run : Does c mix fs argv (start c) xs s) (checked : s.checked = some ())
    (ok : Agrees c fs argv s) (selected : Stage.inputs c fs argv = some p) :
    retained s = some p := by
  have keeps : ∀ {a b ys}, Does c mix fs argv a ys b → Present a → Present b := by
    intro a b ys steps
    induction steps with
    | nil => exact id
    | failed _ _ ih | foreign _ ih => exact ih
    | returned step _ ih => exact fun h => ih (preserve h step)
  obtain ⟨cmd,objs,bind,live⟩ := keeps run (by intro h; contradiction) (by rw [checked]; rfl)
  obtain ⟨⟨x,ys⟩,hx⟩ := Option.isSome_iff_exists.mp cmd
  obtain ⟨us,hu⟩ := Option.isSome_iff_exists.mp objs
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp bind
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp live
  have eq := program (ok.below.command _ hx) (ok.below.objects _ hu)
    (ok.below.binding _ hb) (ok.below.live _ hl)
  rw [← selected,eq]
  simp [retained,hx,hu,hb,hl]

/-- One fresh observation and its replay. Selection and scan soundness
are needed only at this command. Neither supplies a successful stage,
a second schedule, or a placement. -/
theorem ready {j : Command.Job} {sel : Selection} {d : Checks}
    {cold : DriverFreshExits.State} {pool : Pool} {bytes : i.Object → ByteArray}
    {out : ByteArray}
    {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}
    (gnu : m.invocation = DriverFreshExits.driver) (linked : Linked m fs argv sel)
    (hand : HandsFor DriverFreshExits.driver fs argv j) (fresh : Fresh fs cold)
    (objects : Materialized fs bytes s)
    (extracted : DirectOrder d.extracted) (visits : DirectOrder d.visits)
    (got : ∀ b ∈ d.scans, b = false)
    (obs : DriverRouteFresh.observed fs j sel cold pool d (machines bytes s) xs)
    (played : replay c mix fs argv xs (start c) = some s) (output : s.out = some out)
    (faith : Faithful c fs argv) (threads : Threads mix)
    (policies : ∀ p, Stage.inputs c fs argv = some p → DriverLastHint.Policy c p)
    (fits : ∀ p hp a, Stage.addresses c p c.first = some a →
      DriverLastHint.Ordinary (policies p hp).setting ((policies p hp).report a))
    (choose : ∀ p, (driven c).select fs argv = some p →
      ∃ extra kept, Chose m fs argv sel extra kept p)
    (scan : ∀ extra kept p t, Chose m fs argv sel extra kept p →
      (driven c).scan p = some t → (m.slots t).Enough (sel.grown extra) (m.changes p) kept) :
    Returns table .link true xs ∧ Does c mix fs argv (start c) xs s ∧
    Atom.foreign ∉ xs ∧ .call .again true ∉ xs ∧ s.out = some out ∧
    ∃ p t f a extra kept, retained s = some p ∧ (driven c).select fs argv = some p ∧
      Exact c s p t f a ∧
      LinkReference.Equivalence.Ready (driven c) m fs argv sel extra kept p t (c.sections f,a) := by
  have asked := linked.2.1
  rw [gnu] at asked
  obtain ⟨⟨n,within⟩,valid,run,pure_,result⟩ :=
    DriverRouteFresh.execution asked hand fresh objects extracted visits got obs played output
  obtain ⟨_,_,_,cover,_⟩ := asked
  have facts : CommandFacts DriverFreshExits.driver fs argv j (DriverRouteFresh.layout j sel.options d) :=
    ⟨hand,sel.options,cover,rfl⟩
  have direct := ordinary hand cover got
  have schedule : Returns (route (clean (guarded clear)) (next (DriverRouteFresh.layout j sel.options d)))
      .link true xs := by
    rw [settled facts direct]
    exact ⟨n,restrict within pure_⟩
  obtain ⟨no,p,t,f,a,hp,h⟩ :=
    recovered facts direct (accounted _) schedule played faith threads policies fits
  have checked := (gates facts direct (accounted _) schedule played).1
  have same := retained_eq run checked (does_agrees faith threads run start_agrees).1 hp
  obtain ⟨extra,kept,chosen⟩ := choose p hp
  exact ⟨valid,run,pure_,no,result,p,t,f,a,extra,kept,same,hp,h,
    h.ready chosen (scan extra kept p t chosen h.scan)⟩

#print axioms accounted
#print axioms restrict
#print axioms retained_eq
#print axioms ready
end LinkReference.Equivalence.DriverRouteReady
