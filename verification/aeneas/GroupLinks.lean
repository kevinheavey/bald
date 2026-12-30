import GroupTells

/-! **Bald's scan with the tracker of its group passes.** `group_loads` for `GroupPasses` as Bald seeds it. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen)
open bald_resolve_extract_pipeline.bald_resolve_group_passes (GroupPasses)
open LinkResolve (Object Provides Shelf Place Lazy)
namespace GroupTells
open GroupNotes (Eager)
open DrainRun AppendRows DrainStep ScanReplay
open ScanVisits (Visit To)
open SeedNeeds (Table Entry)
open ServeStep (Member)
variable {σ : Type} [Foreign σ] [Calls σ]
variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {pl : Nat → Place} {start reg told : List Object} {G : GroupShadow.Shaded} {used : Object → Prop}
variable {M R : Type} {members : core.ops.function.Fn M Std.Usize (Option Member)} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))} {lists : Lists (σ := σ)} {m : M} {rename : R}
  {definitions : Slice bald_resolve_extract_queue.ReadDefinition} {raise : Table → Member → Table → Prop}

/-- **Bald's scan loads the members that the reference linker loads, in the same order**, if Bald tracks the passes of its groups with `GroupPasses`.
`num` numbers the names, `E` is the list of the symbols of the named files that the tracker starts with (`Listed`), and the rows of each member
spell its names (`Spelled`). A name of the command line alone, such as the entry, has a definition in a named file or in no member. -/
theorem tracked_loads (w : Inputs members lists m raise a start reg told us place used) (seat : Placing a start reg us place pl) (late : Late members m a start reg told us place pl G used)
    (command : ∀ ys, (∀ y ∈ ys, Lazy us y) → ScanLate.Line a start us reg ys place)
    {num : List Std.U8 → Nat} (inj : ∀ a b, num a = num b → a = b) {E : alloc.vec.Vec Eager} {files visit tale} (listed : Listed num a start reg place E files visit tale)
    (spelled : ∀ (i : Std.Usize) o row, a.member i.val = some o → members.call m i = ok (some row) → Spelled names rename num a row o)
    {V : Table → State (σ := σ) → Prop} (quiet : Quiet members names lists m rename definitions raise a start reg us place used V) {t t' : Table} {flags : Slice Bool}
    (at_ : At a t told flags) {chosen0 : Chosen (σ := σ)} {scan0 scan1 : bald_resolve_extract_drain.Scan (σ := σ)} {queue : alloc.vec.Vec Entry} {causes : AppendRows.Causes} {qs : List Slot} {head zero : Std.Usize}
    (none_ : ∀ n, ClaimStep.got chosen0 n = none) (clean : chosen0.walked.keys = []) (hg : chosen0.group_shadows = G) (hw : ScanScript.Plain chosen0.map_walk)
    {base : GroupPasses} (tracker : chosen0.group_passes = .All base) (eager : base.eager = E) (read : base.read.val = 0) (deferred : base.deferred = some ⟨0#usize, alloc.vec.Vec.new _⟩)
    (roots : ∀ e ∈ base.flags.entries, e.2 = bald_resolve_group_growing.SEEN ∧ GroupCalm.Settled a start reg us place (num (GroupNotes.text e.1))) (no_pass : base.changed.keys = [])
    (visits : ∃ vs, chosen0.visits = ok (some vs) ∧ ∀ (i : Std.Usize) v p, a.file i.val = some p → vs.val[i.val]? = some v → To a.base.order v i.val ∧ v.pass.val = 0)
    (slots : queue.val = qs.map Slot.entry) (each : ∀ n q, qs[n]? = some q → ScanStart.Seed a start reg us place causes.val n q)
    (cover : ∀ p ∈ reg, ∀ d ∈ LinkResolve.demands .gnu [p], d.ref.weak = false → ¬LinkResolve.Early (wide a start reg us place) d →
      ¬LinkResolve.Met (wide a start reg us place) ((wide a start reg us place).seed p d) reg d → a.entry d.ref.key ≠ none →
      (p ∈ start ∨ (place p).unit ≤ (place (chosen a p d)).unit) → ∃ q ∈ qs, q.user = p ∧ q.demand = d)
    (empty : ScanTurn.Held a.base.order scan0.pending []) (fresh : ScanNames.Fine scan0.defined ∧ ∀ n, ¬ScanNames.Has scan0.defined n)
    (first_ : zero.val = 0) (last_ : head.val = queue.val.length)
    (visit_ : bald_resolve_extract_drain.wait_for_first_visits t chosen0 queue.deref causes.deref flags scan0 zero = ok scan1)
    (before : V t ⟨head, chosen0, queue, causes, flags, scan1⟩) {s' : State (σ := σ)}
    (run : Rounds members names lists m rename definitions raise t ⟨head, chosen0, queue, causes, flags, scan1⟩ t' s') {u} (end_ : s'.scan.pending.pop = ok (none, u))
    {linked : List Object} (reference : LinkResolve.Links start us linked) :
    ∃ ys, At a t' (ScanAsks.tab told reg (reg ++ ys)) s'.flags ∧ (∀ o, o ∈ linked ↔ o ∈ reg ++ ys) ∧ open Classical in linked.filter (· ∉ reg) = ys := by
  have one_file : ∀ i j o, a.file i = some o → a.file j = some o → i = j := fun i j o hi hj => by
    have h := w.seated.index i j o o hi hj
    have k := w.seated.index j i o o hj hi
    have : ¬(place o).Lt (place o) := by unfold LinkResolve.Place.Lt; omega
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · exact this (h.mp l)
    · exact this (k.mp l)
  exact GroupCalm.group_loads w seat late command (tracks inj (GroupCalm.laid w seat command) late.named one_file listed spelled) quiet at_ none_ clean hg hw
    (rs := base.flags.entries.map fun e => num (GroupNotes.text e.1)) (fun k hk => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk; exact (roots e he).2)
    (by rw [tracker]; exact begins eager read deferred no_pass inj fun e he => (roots e he).1) visits slots each cover empty fresh first_ last_ visit_ before run end_ reference
#print axioms tracked_loads
end GroupTells
