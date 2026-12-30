import MachoLiveStep
import MachoLiveSettle
import Mathlib.Tactic.Choose

/-! **The workers of a walk mark all that its start leads to.** Each worker is the translated `visit` with the translated `expand`. What it
hears from the marks is arbitrary, apart from what `Walk` says: a mark is found set only if some worker set it, or if it was set before.

That a scope runs every job that it is given to the end, and that a worker alone hears that a mark is new, is what rayon and an atomic swap do.
The translation doesn't show it. -/
open Aeneas Aeneas.Std Result bald_macho_live MachoLiveStep
open PartialLoop (bound)
open PeWalkMarks (Mark Edge)
namespace MachoLiveRun
set_option linter.unusedSimpArgs false

/-! ## Turns in any order -/

section Marks
variable {Node Name : Type}

abbrev Turn (Node Name : Type) := PeWalkMarks.Turn Node Name

/-- **All that the workers did**, as in `PeWalkMarks`. Here some names are taken before the work. Their definitions are in `start`. -/
structure Work (edges : Node → Edge Node Name → Prop) (leads : Name → Option Node) (start : List Node) (taken : Name → Prop) (turns : List (Turn Node Name)) : Prop where
  right : ∀ t ∈ turns, t.Right edges leads
  started : ∀ n ∈ start, ∃ t ∈ turns, t.node = n
  queued : ∀ t ∈ turns, ∀ n ∈ t.queued, ∃ u ∈ turns, u.node = n
  honest : ∀ t ∈ turns, ∀ m, (m, false) ∈ t.asked → (∃ u ∈ turns, (m, true) ∈ u.asked) ∨ (∃ n ∈ start, m = .node n) ∨ ∃ k, taken k ∧ m = .name k
  known : ∀ k, taken k → ∀ n, leads k = some n → n ∈ start

/-- What is marked in the end, and which names something refers to. -/
def Marked (start : List Node) (turns : List (Turn Node Name)) (n : Node) : Prop := n ∈ start ∨ ∃ t ∈ turns, (.node n, true) ∈ t.asked
def Taken (taken : Name → Prop) (turns : List (Turn Node Name)) (k : Name) : Prop := taken k ∨ ∃ t ∈ turns, (.name k, true) ∈ t.asked

variable {edges : Node → Edge Node Name → Prop} {leads : Name → Option Node} {start : List Node} {taken : Name → Prop} {turns : List (Turn Node Name)}

private theorem passed (w : Work edges leads start taken turns) {t : Turn Node Name} (mem : t ∈ turns) {n : Node} (h : t.Passes n) : Marked start turns n := by
  obtain ⟨new, h⟩ := h
  cases new with
  | true => exact .inr ⟨t, mem, h⟩
  | false =>
    rcases w.honest t mem _ h with h | ⟨s, ms, e⟩ | ⟨_, _, e⟩
    · exact .inr h
    · cases e; exact .inl ms
    · cases e

/-- The definition of a name that something refers to is marked. -/
theorem taken_leads (w : Work edges leads start taken turns) {k : Name} (h : Taken taken turns k) {n : Node} (to_ : leads k = some n) : Marked start turns n := by
  rcases h with h | ⟨t, mem, h⟩
  · exact .inl (w.known k h n to_)
  · exact passed w mem ((w.right t mem).follows k h n to_)

/-- **The marks are closed.** -/
theorem work_closed (w : Work edges leads start taken turns) {n : Node} (h : Marked start turns n) :
    (∀ m, edges n (.node m) → Marked start turns m) ∧ ∀ k, edges n (.name k) → Taken taken turns k := by
  obtain ⟨t, mem, rfl⟩ : ∃ t ∈ turns, t.node = n := by
    rcases h with h | ⟨t, mem, h⟩
    · exact w.started n h
    · exact w.queued t mem n ((w.right t mem).queues n h)
  have right := w.right t mem
  refine ⟨fun m e => passed w mem (right.nodes m e), fun k e => ?_⟩
  obtain ⟨new, h⟩ := right.names k e
  cases new with
  | true => exact .inr ⟨t, mem, h⟩
  | false =>
    rcases w.honest t mem _ h with h | ⟨_, _, e⟩ | ⟨j, h, e⟩
    · exact .inr h
    · cases e
    · cases e; exact .inl h

end Marks

/-! ## Workers -/

variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the walk reads. -/
structure Setting (σ : Type) [Foreign σ] where
  graph : graph.Graph (σ := σ)
  leads : Name → Option Ref
  called : Std.U32 → Std.U32 → Name

structure Setting.Good (g : Setting σ) : Prop where
  names : Names g.graph g.leads g.called
  wide : Wide g.graph

variable {S : Type} {g : Setting σ} {marks : graph.Marks S} {log : S → Asked}

/-- How a worker behaves, apart from what the marks are asked: whether it can share its work, and which other atoms it reaches after each turn. -/
structure Habit (S : Type) where
  shares : S → Result Bool
  joins : S → Result (S × Stack)

/-- To find the others it needs no marks. -/
def Habit.quiet (h : Habit S) (log : S → Asked) : Prop := ∀ s s' more, h.joins s = ok (s', more) → log s' = log s

/-- `Spawner` and `Waking`: a worker expands with the marks that all share, and may share its work at any time. Only `Waking` has others join. -/
def worker (g : Setting σ) (marks : graph.Marks S) (habit : Habit S) : walk.Worker (S × List (List Ref)) where
  expand t n stack := do
    let (s, stack) ← graph.Graph.expand marks g.graph n t.1 stack
    let (s, joined) ← habit.joins s
    let (s, stack) ← graph.push_all marks s stack joined
    ok ((s, t.2), stack)
  shares t := habit.shares t.1
  spawn t work := ok (t.1, t.2 ++ [work.val])
  prefetch _ _ := ok ()

abbrev Lead (g : Setting σ) := Leads g.graph g.called

/-- What a worker has done: its turns are all in its record, and what they queued is done, left to others or still owed. -/
structure Doing (g : Setting σ) (log : S → Asked) (first : S) (work : List Ref) (t : S × List (List Ref)) (todo : List Ref) (turns : List (Turn Ref Name)) : Prop where
  log : log t.1 = log first ++ turns.flatMap (·.asked)
  right : ∀ u ∈ turns, u.Right (Lead g) g.leads
  taken : ∀ n, n ∈ work ∨ (∃ u ∈ turns, n ∈ u.queued) → (∃ u ∈ turns, u.node = n) ∨ (∃ b ∈ t.2, n ∈ b) ∨ n ∈ todo

theorem visit_does (good : g.Good) (l : Logged marks log) {habit : Habit S} (quiet : habit.quiet log) {first last : S} {work : Stack} {given : List (List Ref)}
    (run : walk.visit (worker g marks habit) (first, []) work = ok (last, given)) : ∃ turns, Doing g log first work.val (last, given) [] turns := by
  refine MachoLiveVisit.visit_exact (Owes := fun t todo => ∃ turns, Doing g log first work.val t todo turns) ⟨?_, ?_, ?_⟩
    ⟨[], by simp, by simp, fun n h => by simpa using h⟩ run
  · rintro ⟨s, b⟩ n stack ⟨s', b'⟩ stack' ⟨turns, d⟩ step
    simp only [worker] at step
    obtain ⟨⟨s1, st1⟩, expanded, step⟩ := bound step
    obtain ⟨a1, did1⟩ := expand_exact l good.names good.wide expanded
    obtain ⟨⟨s2, more⟩, joins, step⟩ := bound step
    obtain ⟨⟨s3, st⟩, pushed, step⟩ := bound step
    cases ok_injective step
    obtain ⟨a2, did2⟩ := push_all_exact (leads := g.leads) l pushed
    have between : Did log g.leads (fun _ => False) [] s1 s2 st1 st1 := ⟨by simpa using quiet _ _ _ joins, by simp [fresh], by simp, fun _ h => h.elim⟩
    obtain ⟨asked, did⟩ : ∃ asked, Did log g.leads (Lead g n) asked s s' stack stack' := ⟨_, (did1.trans between fun _ h => .inl h).trans did2 fun _ h => .inl h⟩
    have own : ∀ m, m ∈ fresh asked ↔ (.node m, true) ∈ asked := by
      intro m
      simp only [fresh, List.mem_filterMap]
      constructor
      · rintro ⟨x, mem, e⟩
        split at e
        · cases e; exact mem
        · cases e
      · exact fun mem => ⟨_, mem, rfl⟩
    let u : Turn Ref Name := ⟨n, asked, fresh asked⟩
    have right : u.Right (Lead g) g.leads := ⟨fun m => did.passes (.node m), fun k => did.passes (.name k), did.follows, fun m mem => (own m).mpr mem⟩
    refine ⟨turns ++ [u], by simp [did.log, d.log, u], fun v mem => ?_, fun m hm => ?_⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact d.right v mem
      · rw [List.mem_singleton.mp mem]; exact right
    · have queue : m ∈ fresh asked → m ∈ stack'.val := fun h => by rw [did.stack]; exact List.mem_append_right _ h
      have old : m ∈ work.val ∨ (∃ u ∈ turns, m ∈ u.queued) → (∃ v ∈ turns ++ [u], v.node = m) ∨ (∃ c ∈ b, m ∈ c) ∨ m ∈ stack'.val := by
        intro h
        rcases d.taken m h with ⟨v, hv, h⟩ | h | h
        · exact .inl ⟨v, List.mem_append_left _ hv, h⟩
        · exact .inr (.inl h)
        · rcases List.mem_append.mp h with h | h
          · exact .inr (.inr (by rw [did.stack]; exact List.mem_append_left _ h))
          · exact .inl ⟨u, by simp, (List.mem_singleton.mp h).symm⟩
      rcases hm with hm | ⟨v, hv, hm⟩
      · exact old (.inl hm)
      · rcases List.mem_append.mp hv with hv | hv
        · exact old (.inr ⟨v, hv, hm⟩)
        · rw [List.mem_singleton.mp hv] at hm
          exact .inr (.inr (queue hm))
  · rintro ⟨s, b⟩ x y same ⟨turns, d⟩
    exact ⟨turns, d.log, d.right, fun n h => (d.taken n h).imp_right (·.imp_right same.mem_iff.mp)⟩
  · rintro ⟨s, b⟩ w rest ⟨s', b'⟩ ⟨turns, d⟩ step
    cases ok_injective step
    refine ⟨turns, d.log, d.right, fun n h => ?_⟩
    rcases d.taken n h with h | ⟨c, hc, h⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨c, List.mem_append_left _ hc, h⟩)
    · rcases List.mem_append.mp h with h | h
      · exact .inr (.inl ⟨w.val, by simp, h⟩)
      · exact .inr (.inr h)

/-- One job, as it ran: the atoms that it was given, and those that it left to others. -/
structure Job (S : Type) where
  first : S
  work : Stack
  last : S
  given : List (List Ref)
  habit : Habit S

/-- **All jobs of a walk so far**, in all its rounds. It began with the atoms of `start`, each marked, and with some names taken. -/
structure Walk (g : Setting σ) (marks : graph.Marks S) (log : S → Asked) (start : List Ref) (taken : Name → Prop) (jobs : List (Job S)) : Prop where
  ran : ∀ j ∈ jobs, j.habit.quiet log ∧ walk.visit (worker g marks j.habit) (j.first, []) j.work = ok (j.last, j.given)
  started : ∀ n ∈ start, ∃ j ∈ jobs, n ∈ j.work.val
  /-- What a worker leaves to others is a job that starts later. The jobs are in the order in which they start. -/
  spawned : ∀ (i : Nat) j, jobs[i]? = some j → ∀ b ∈ j.given, ∃ (i' : Nat) (k : Job S), i < i' ∧ jobs[i']? = some k ∧ k.work.val = b
  /-- Whoever hears that a mark is set can rely on it: a worker set it, or it was set before. -/
  asked : ∀ j ∈ jobs, ∃ new, log j.last = log j.first ++ new ∧ ∀ m, (m, false) ∈ new →
    (∃ k ∈ jobs, ∃ more, log k.last = log k.first ++ more ∧ (m, true) ∈ more) ∨ (∃ n ∈ start, m = .node n) ∨ ∃ k, taken k ∧ m = .name k
  known : ∀ k, taken k → ∀ n, g.leads k = some n → n ∈ start

/-- Some worker was the first to set the mark. -/
def Sets (log : S → Asked) (jobs : List (Job S)) (m : Mark Ref Name) : Prop := ∃ j ∈ jobs, ∃ new, log j.last = log j.first ++ new ∧ (m, true) ∈ new

def Reached (log : S → Asked) (start : List Ref) (jobs : List (Job S)) (n : Ref) : Prop := n ∈ start ∨ Sets log jobs (.node n)
def Referred (log : S → Asked) (taken : Name → Prop) (jobs : List (Job S)) (k : Name) : Prop := taken k ∨ Sets log jobs (.name k)

/-- **The marks are closed when the workers are done.** -/
theorem walk_exact (good : g.Good) (l : Logged marks log) {start : List Ref} {taken : Name → Prop} {jobs : List (Job S)} (walk : Walk g marks log start taken jobs) :
    (∀ n, Reached log start jobs n → (∀ m, Lead g n (.node m) → Reached log start jobs m) ∧ ∀ k, Lead g n (.name k) → Referred log taken jobs k) ∧
      ∀ k, Referred log taken jobs k → ∀ n, g.leads k = some n → Reached log start jobs n := by
  have each : ∀ j ∈ jobs, ∃ turns, Doing g log j.first j.work.val (j.last, j.given) [] turns := fun j mem => visit_does good l (walk.ran j mem).1 (walk.ran j mem).2
  choose! turns does using each
  have same : ∀ j ∈ jobs, ∀ new, log j.last = log j.first ++ new → new = (turns j).flatMap (·.asked) :=
    fun j mem new h => List.append_cancel_left (h.symm.trans (does j mem).log)
  have sets : ∀ m, Sets log jobs m ↔ ∃ t ∈ jobs.flatMap turns, (m, true) ∈ t.asked := by
    intro m
    constructor
    · rintro ⟨j, mem, new, h, asked⟩
      rw [same j mem new h] at asked
      obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp asked
      exact ⟨u, List.mem_flatMap.mpr ⟨j, mem, hu⟩, h⟩
    · rintro ⟨u, hu, h⟩
      obtain ⟨j, mem, hu⟩ := List.mem_flatMap.mp hu
      exact ⟨j, mem, _, (does j mem).log, List.mem_flatMap.mpr ⟨u, hu, h⟩⟩
  -- Whatever some job is given has its turn there, or in the job that this one leaves it to.
  have turn : ∀ (left i : Nat) (j : Job S) (m : Ref), jobs.length ≤ i+left → jobs[i]? = some j → m ∈ j.work.val ∨ (∃ u ∈ turns j, m ∈ u.queued) →
      ∃ u ∈ jobs.flatMap turns, u.node = m := by
    intro left
    induction left with
    | zero =>
      intro i j m far at_
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp at_
      omega
    | succ left ih =>
      intro i j m far at_ h
      have mem := List.mem_of_getElem? at_
      rcases (does j mem).taken m h with ⟨u, hu, h⟩ | ⟨b, hb, h⟩ | h
      · exact ⟨u, List.mem_flatMap.mpr ⟨j, mem, hu⟩, h⟩
      · obtain ⟨i', k, later, at', same⟩ := walk.spawned i j at_ b hb
        exact ih i' k m (by omega) at' (.inl (same ▸ h))
      · cases h
  have turn : ∀ j ∈ jobs, ∀ m, m ∈ j.work.val ∨ (∃ u ∈ turns j, m ∈ u.queued) → ∃ u ∈ jobs.flatMap turns, u.node = m := by
    intro j mem m h
    obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    exact turn jobs.length i j m (by omega) at_ h
  have work : Work (Lead g) g.leads start taken (jobs.flatMap turns) := by
    refine ⟨fun u hu => ?_, fun m hm => ?_, fun u hu m hm => ?_, fun u hu m hm => ?_, walk.known⟩
    · obtain ⟨j, mem, hu⟩ := List.mem_flatMap.mp hu
      exact (does j mem).right u hu
    · obtain ⟨j, mem, h⟩ := walk.started m hm
      exact turn j mem m (.inl h)
    · obtain ⟨j, mem, hu⟩ := List.mem_flatMap.mp hu
      exact turn j mem m (.inr ⟨u, hu, hm⟩)
    · obtain ⟨j, mem, hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨new, h, honest⟩ := walk.asked j mem
      rw [same j mem new h] at honest
      exact (honest m (List.mem_flatMap.mpr ⟨u, hu, hm⟩)).imp_left (sets m).mp
  have reached : ∀ n, Reached log start jobs n ↔ Marked start (jobs.flatMap turns) n := fun n => or_congr_right (sets _)
  have referred : ∀ k, Referred log taken jobs k ↔ Taken taken (jobs.flatMap turns) k := fun k => or_congr_right (sets _)
  refine ⟨fun n h => ?_, fun k h n to_ => (reached n).mpr (taken_leads work ((referred k).mp h) to_)⟩
  obtain ⟨nodes, names⟩ := work_closed work ((reached n).mp h)
  exact ⟨fun m e => (reached m).mpr (nodes m e), fun k e => (referred k).mpr (names k e)⟩

/-! ## The whole walk -/

/-- What `Asking` was asked. It answers that atoms are not new, but names are. -/
abbrev Questions := {asked : Asked // ∀ k, (.name k, false) ∉ asked}

/-- `Asking`: it learns whether an atom refers to something live, and marks nothing. -/
def asking : graph.Marks Questions where
  reach s n := ok (false, ⟨s.1 ++ [(.node n, false)], by simpa using s.2⟩)
  «name» s k := ok (true, ⟨s.1 ++ [(.name k, true)], by simpa using s.2⟩)

/-- Whether something that it was asked for is live. -/
def Questions.live (marked : Ref → Prop) (referred : Name → Prop) (s : Questions) : Prop :=
  (∃ n b, (.node n, b) ∈ s.1 ∧ marked n) ∨ ∃ k b, (.name k, b) ∈ s.1 ∧ referred k

/-- Whether something is live that an atom's own records lead to. -/
def Wakes (g : Setting σ) (marked : Ref → Prop) (referred : Name → Prop) (atom : Ref) : Prop :=
  (∃ n, Refers g.graph g.called atom (.node n) ∧ marked n) ∨
    ∃ k, Refers g.graph g.called atom (.name k) ∧ (referred k ∨ ∃ n, g.leads k = some n ∧ marked n)

theorem asked_exact (good : g.Good) {marked : Ref → Prop} {referred : Name → Prop} {atom : Ref} {stack stack' : Stack} {seen : Questions}
    (run : graph.Graph.refer asking g.graph atom ⟨[], by simp⟩ stack = ok (seen, stack')) (wakes : Wakes g marked referred atom) : seen.live marked referred := by
  have l : Logged asking (fun s : Questions => s.1) := by
    constructor
    · intro s n b s' h; cases ok_injective h; rfl
    · intro s k b s' h; cases ok_injective h; rfl
  obtain ⟨asked, did⟩ := refer_exact l good.names good.wide run
  have all : seen.1 = asked := did.log.trans (List.nil_append _)
  rcases wakes with ⟨n, e, h⟩ | ⟨k, e, h⟩
  · obtain ⟨new, mem⟩ := did.passes _ e
    exact .inl ⟨n, new, all ▸ mem, h⟩
  · obtain ⟨new, mem⟩ := did.passes _ e
    cases new with
    | false => exact (seen.2 k (all ▸ mem)).elim
    | true =>
      rcases h with h | ⟨n, to_, h⟩
      · exact .inr ⟨k, true, all ▸ mem, h⟩
      · obtain ⟨new, mem⟩ := did.follows k mem n to_
        exact .inl ⟨n, new, all ▸ mem, h⟩

variable {T : Type}

/-- **What the walk does for `settle`** (`Running`). `jobs` are those of all scopes so far, and `start` has the atoms that were marked for another reason than
a reference: roots, and those of S_ATTR_LIVE_SUPPORT that joined. -/
structure Runs (g : Setting σ) (marks : graph.Marks S) (log : S → Asked) (taken : Name → Prop) (inst : walk.Rounds T) (start : T → List Ref) (jobs : T → List (Job S)) : Prop where
  /-- A scope runs until no work is left for the atoms that it is given. If the others have been worked on, all of them have. -/
  run : ∀ t new support t', inst.run t new support = ok t' → (∀ n ∈ start t, n ∈ new.val ∨ ∃ j ∈ jobs t, n ∈ j.work.val) →
    (∀ k, taken k → ∀ n, g.leads k = some n → n ∈ start t) → start t' = start t ∧ Walk g marks log (start t') taken (jobs t') ∧ jobs t <+: jobs t'
  is_marked : ∀ t a b, inst.is_marked t a = ok b → (b = true ↔ Reached log (start t) (jobs t) a)
  supported : ∀ t a b, inst.supported t a = ok b → ∃ seen stack, graph.Graph.refer asking g.graph a ⟨[], by simp⟩ (.new _) = ok (seen, stack) ∧
    (b = true ↔ seen.live (Reached log (start t) (jobs t)) (Referred log taken (jobs t)))
  mark : ∀ t a t', inst.mark t a = ok t' → start t' = start t ++ [a] ∧ jobs t' = jobs t

private theorem Sets.more {jobs jobs' : List (Job S)} (h : jobs <+: jobs') {m} (sets : Sets log jobs m) : Sets log jobs' m := by
  obtain ⟨j, mem, rest⟩ := sets
  exact ⟨j, h.subset mem, rest⟩

/-- **When the walk ends, all is marked that a marked atom leads to, that a name leads to which one of them refers to, and that has a reason to live.** -/
theorem settled {taken : Name → Prop} {inst : walk.Rounds T} {start : T → List Ref} {jobs : T → List (Job S)} (runs : Runs g marks log taken inst start jobs)
    (good : g.Good) (l : Logged marks log) {t t' : T} {frontier support : Stack} (roots : start t = frontier.val)
    (known : ∀ k, taken k → ∀ n, g.leads k = some n → n ∈ frontier.val) (run : walk.settle inst t frontier support = ok t') :
    let marked := Reached log (start t') (jobs t')
    let referred := Referred log taken (jobs t')
    (∀ n ∈ frontier.val, marked n) ∧ (∀ n, marked n → (∀ m, Lead g n (.node m) → marked m) ∧ ∀ k, Lead g n (.name k) → referred k) ∧
      (∀ k, referred k → ∀ n, g.leads k = some n → marked n) ∧ ∀ a ∈ support.val, Wakes g marked referred a → marked a := by
  have c : MachoLiveSettle.Contract inst (fun t a => Reached log (start t) (jobs t) a) (fun t => Walk g marks log (start t) taken (jobs t))
      (fun t new => (∀ n ∈ start t, n ∈ new ∨ ∃ j ∈ jobs t, n ∈ j.work.val) ∧ ∀ k, taken k → ∀ n, g.leads k = some n → n ∈ start t)
      (fun t a => Wakes g (Reached log (start t) (jobs t)) (Referred log taken (jobs t)) a) := by
    refine ⟨fun t new support t' todo ran => ?_, runs.is_marked, fun t a ran wakes => ?_, fun t done_ => ⟨fun n h => .inr (done_.started n h), done_.known⟩,
      fun t a new t' todo ran => ?_⟩
    · obtain ⟨same, walk, more⟩ := runs.run _ _ _ _ ran todo.1 todo.2
      exact ⟨walk, fun a h => by unfold Reached at h ⊢; rw [same]; exact h.imp_right (·.more more)⟩
    · obtain ⟨seen, stack, asked, is⟩ := runs.supported _ _ _ ran
      exact Bool.noConfusion (is.mpr (asked_exact good asked wakes))
    · obtain ⟨more, same⟩ := runs.mark _ _ _ ran
      refine ⟨⟨fun n h => ?_, fun k h n to_ => ?_⟩, ?_, fun b h => ?_⟩
      · rw [more, List.mem_append] at h
        rcases h with h | h
        · exact (todo.1 n h).imp (List.mem_append_left _) (by rw [same]; exact id)
        · exact .inl (List.mem_append_right _ h)
      · rw [more]; exact List.mem_append_left _ (todo.2 k h n to_)
      · exact .inl (by rw [more]; simp)
      · unfold Reached at h ⊢
        rw [more, same]
        exact h.imp_left (List.mem_append_left _)
  obtain ⟨walk, keeps, supports⟩ := MachoLiveSettle.settle_exact c ⟨fun n h => .inl (roots ▸ h), by rw [roots]; exact known⟩ run
  obtain ⟨closed, names⟩ := walk_exact good l walk
  exact ⟨fun n h => keeps n (.inl (roots ▸ h)), closed, names, supports⟩

#print axioms asked_exact
#print axioms settled
#print axioms work_closed
#print axioms walk_exact
end MachoLiveRun
