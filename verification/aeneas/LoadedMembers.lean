import DrainLoop
import LateLoop

/-! The members that the Rust drain loads are those that the reference linker loads. `Ran` is what `LateLoop.whole_exact` says of
`drain_with_threshold`: the queue is served to its end, and then the late references are decided. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
open LinkResolve (Object Demand Owners Provides Shelf Place Lazy demands)
namespace LoadedMembers
open DrainRun AppendRows DrainStep SettleRun SegmentServe DrainLoop LateLoop
open SeedNeeds (Table Entry)
open ServeStep (Member Takes)
open ProviderPick (number several)
variable {σ : Type} [Foreign σ] [Calls σ]

section
variable {M R : Type} (members : core.ops.function.Fn M Std.Usize (Option Member))
  (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
  (m : M) (rename : R) (why : Bool) (raise : Table → Member → Table → Prop)
variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start : List Object}

/-- What is assumed of `V` for the late references. It holds after one of them goes to the end of the queue. One that shares a group with
its first provider is dropped only if its member is loaded: otherwise the drain reports the name. -/
structure Waits (V : Table → State (σ := σ) → List (Option Std.Usize) → Prop) (late : List (Option Std.Usize × Slot)) : Prop where
  push : ∀ {t s u p queue causes}, V t s u → p ∈ late → queue.val = s.queue.val ++ [p.2.entry] → V t { s with queue := queue, causes := causes } (u ++ [p.1])
  shared : ∀ {t s u p}, V t s u → p ∈ late → p.2.entry.wanted t s.flags = ok none → p.2.entry.in_group = true →
    ∃ k, p.2.entry.member = some k ∧ s.flags.val[number k]? = some true

theorem lates_kept {t s L t' s'} (run : Lates (σ := σ) members names m rename why raise t s L t' s') : DrainKeeps.Kept s.chosen s'.chosen := by
  induction run with
  | nil => exact .refl _
  | drop _ _ ih => exact ih
  | serve _ _ _ _ steps _ _ ih => exact (DrainKeeps.steps_kept members names m rename why raise steps).trans ih

/-- The late references are decided as the model decides them. -/
theorem lates_exact (w : World (σ := σ) members m raise a us place) {V : Table → State (σ := σ) → List (Option Std.Usize) → Prop}
    (calm : Calm members names m rename why raise a V) {late : List (Option Std.Usize × Slot)} (waits : Waits V late) {t s L t' s'}
    (run : Lates members names m rename why raise t s L t' s') : ∀ {ls : List (Option Std.Usize × Slot)} {u live}, ls.map (·.2.entry) = L →
      (∀ p ∈ ls, p ∈ late ∧ Ready a start place p.1 p.2) → V t s u → s.head.val = s.queue.val.length → u.length = s.queue.val.length → At a t live s.flags → Known a live s.chosen →
      s'.chosen.contested.1 = false → s.chosen.group_shadows.entries = [] →
      ∃ live', At a t' live' s'.flags ∧ ∀ result, Drain a start live' [] (ownOf a s'.chosen) result → Drain a start live (ls.map (·.2)) (ownOf a s.chosen) result := by
  induction run with
  | nil =>
    intro ls u live items _ _ _ _ at_ _ _ _
    cases List.map_eq_nil_iff.1 items
    exact ⟨live,at_,fun _ h => h⟩
  | @drop t s q qs t' s' why_ _ ih =>
    intro ls u live items good now ended long at_ known silent hidden
    cases ls with
    | nil => cases items
    | cons p ls =>
      cases items
      obtain ⟨mem,ready⟩ := good p (by simp)
      obtain ⟨live',at',drain⟩ := ih rfl (fun p m => good p (by simp [m])) now ended long at_ known silent hidden
      obtain ⟨k,hk,place_⟩ := ready.provider
      have gone := dropped (flags := s.flags) hk why_
      refine ⟨live',at',fun result h => .drop at_ gone (fun _ group => ?_) (drain _ h)⟩
      obtain ⟨k',hk',on⟩ := waits.shared now mem gone group
      cases Option.some.inj (hk.symm.trans hk')
      exact (at_.flag _ _ place_).1 on
  | @serve t s q qs t1 s1 t' s' queue causes i open_ target off push steps over rest_ ih =>
    intro ls u live items good now ended long at_ known silent hidden
    cases ls with
    | nil => cases items
    | cons p ls =>
      cases items
      obtain ⟨mem,ready⟩ := good p (by simp)
      obtain ⟨u1,traced_⟩ := traced members names m rename why raise steps (u ++ [p.1])
      have quiet_ : s1.chosen.contested.1 = false := Bool.eq_false_iff.mpr fun x => by
        have := (lates_kept members names m rename why raise rest_).1 x
        rw [silent] at this; cases this
      have hidden_ : s1.chosen.group_shadows.entries = [] := by rw [(traced_kept members names m rename why raise traced_).2]; exact hidden
      obtain ⟨live1,end1,long1,now1,at1,known1,drain1⟩ := steps_exact members names m rename why raise w calm traced_ (start := start) (waits.push now mem push) quiet_ hidden over
        (by show s.head.val ≤ queue.val.length; rw [push,ended]; simp) at_ known (slots := [p.2]) (by
          refine ⟨?_,?_,?_,by simp⟩
          · show _ = queue.val.length
            rw [push]; simp [long]
          · show _ = queue.val.drop s.head.val
            rw [push,ended]; simp
          · show List.Forall₂ _ (List.drop s.head.val _) _
            rw [ended,← long]
            simpa using ready)
      obtain ⟨live',at',drain⟩ := ih rfl (fun p m => good p (by simp [m])) now1 end1 long1 at1 known1 silent hidden_
      exact ⟨live',at',fun result h => drain1 _ _ (drain _ h)⟩

/-- What `LateLoop.whole_exact` gives for a drain that returns without asking for a restart. No name is contested. -/
def Ran (t : Table) (s : State (σ := σ)) (late : List Entry) (t' : Table) (flags : Slice Bool) : Prop :=
  ∃ t1 s1 s2, Steps members names m rename why raise t s t1 s1 ∧ s1.queue.val.length ≤ s1.head.val ∧ Lates members names m rename why raise t1 s1 late t' s2 ∧ s2.flags = flags ∧
    s2.chosen.contested.1 = false

/-- **The members that the drain loads are those that the reference linker loads.** The drain starts without claims, after the files
`reg` of the command. Its queue has every reference that these files leave open: `slots`, and then the late ones. -/
theorem members_exact (w : World (σ := σ) members m raise a us place) {V : Table → State (σ := σ) → List (Option Std.Usize) → Prop}
    (calm : Calm members names m rename why raise a V) {late : List (Option Std.Usize × Slot)} (waits : Waits V late) {t t' : Table} {s : State (σ := σ)}
    {u : List (Option Std.Usize)} {flags : Slice Bool} (first : V t s u) (run : Ran members names m rename why raise t s (late.map (·.2.entry)) t' flags)
    {reg linked : List Object} (command : ∀ xs, (∀ x ∈ xs, Lazy us x) → Command a start us reg xs place)
    (fresh : ∀ n, ClaimStep.got s.chosen n = none) (shadow : s.chosen.group_shadows.entries = []) (at_ : At a t reg s.flags) (zero : s.head.val = 0) {slots : List Slot} (rest : Rest a start place s u slots)
    (ready : ∀ p ∈ late, Ready a start place p.1 p.2)
    (stands : ∀ q ∈ slots ++ late.map (·.2), q.user ∈ reg ∧ q.demand ∈ demands .gnu [q.user] ∧ q.demand.ref.weak = false ∧ ¬LinkResolve.Served reg q.demand)
    (covers : ∀ p ∈ reg, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬LinkResolve.Served reg d → a.entry d.ref.key ≠ none →
      ∃ q ∈ slots ++ late.map (·.2), q.user = p ∧ q.demand = d)
    (reference : LinkResolve.Links start us linked) {i : Nat} {o : Object} (here : a.member i = some o) : o ∈ linked ↔ flags.val[i]? = some true := by
  obtain ⟨t1,s1,s2,steps,over,lates,rfl,silent⟩ := run
  obtain ⟨u1,traced_⟩ := traced members names m rename why raise steps u
  have none_ : ∀ k, ownOf a s.chosen k = none := by
    intro k
    by_cases many : Several a k
    · obtain ⟨e,he,m⟩ := many
      obtain ⟨v,_,hv⟩ := ProviderPick.key_exact e
      rw [own_some he m hv,fresh]; rfl
    · exact own_none many
  have quiet_ : s1.chosen.contested.1 = false := Bool.eq_false_iff.mpr fun x => by
    have := (lates_kept members names m rename why raise lates).1 x
    rw [silent] at this; cases this
  have hidden_ : s1.chosen.group_shadows.entries = [] := by rw [(traced_kept members names m rename why raise traced_).2]; exact shadow
  obtain ⟨live1,end1,long1,now1,at1,known1,drain1⟩ := steps_exact members names m rename why raise w calm traced_ first quiet_ shadow over (by omega) at_
    (by intro k e v j cl _ _ _ g; rw [fresh] at g; cases g) rest
  obtain ⟨result,at',drain2⟩ := lates_exact members names m rename why raise w calm waits lates (start := start) rfl (fun p mem => ⟨mem,ready p mem⟩) now1 end1 long1 at1 known1 silent hidden_
  have drain := drain1 _ _ (drain2 _ .done)
  obtain ⟨xs,rfl,each⟩ := adds_only drain
  have all : ∀ q ∈ slots ++ late.map (·.2), Stands a start place q := by
    intro q mem
    rcases List.mem_append.1 mem with mem | mem
    · have each := rest.2.2.1
      clear * - each mem
      generalize u.drop s.head.val = l at each
      induction each with
      | nil => cases mem
      | cons one _ ih =>
        rcases List.mem_cons.1 mem with rfl | mem
        · exact one.toStands
        · exact ih mem
    · obtain ⟨p,mp,rfl⟩ := List.mem_map.1 mem
      exact (ready p mp).toStands
  exact (DrainRun.drain_exact (command xs fun x mem => (w.seated.members x).mpr (each x mem)) w.seated w.once w.base w.free none_ drain (fun q mem => ⟨all q mem,stands q mem⟩) covers reference o).trans (at'.flag i o here).symm
#print axioms members_exact
end
end LoadedMembers
