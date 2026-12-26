import PairLoads
import GroupFirst
import GroupLinks

/-! Every assumption of `tracked_loads` holds for the link in `PairWitness`, whose three files are in one group. So the tracker of its passes
does what the theorem says, on the translated loop. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_lazy_table bald_resolve_extract_pipeline.bald_resolve_lazy_providers
open bald_resolve_extract_pipeline.bald_input_facts.member (LazySym)
open bald_resolve_extract_pipeline.bald_resolve_group_passes (GroupPasses)
open LinkResolve (Object Defn Demand Served Offers Provides Shelf Place Lazy demands)
namespace PairWitness
open DrainRun DrainStep ScanReplay AppendRows ScanStart
open ProviderPick (number several label)
open ScanWitness (vec mem nameRef spelt Visit Waiting Chosen)

/-- A number for each spelling: 1 and 2 for the names of the link. -/
def num : List Std.U8 → Nat
  | [] => 0
  | b :: bs => b.val + 1 + 257 * num bs

theorem num_inj : ∀ a b, num a = num b → a = b := by
  intro a
  induction a with
  | nil => intro b h; cases b with
    | nil => rfl
    | cons y ys => simp only [num] at h; omega
  | cons x xs ih => intro b h; cases b with
    | nil => simp only [num] at h; omega
    | cons y ys =>
      simp only [num] at h
      have hx : x.val < 256 := x.hBounds
      have hy : y.val < 256 := y.hBounds
      have e : x = y := UScalar.eq_of_val_eq (by omega)
      rw [e, ih ys (by omega)]

theorem numbers : num (spelling one).val = 1 ∧ num (spelling two).val = 2 := by
  constructor
  · have : (spelling one).val = [0#u8] := by simp [spelling, show label one = 1 by decide]
    rw [this]; rfl
  · have : (spelling two).val = [1#u8] := by simp [spelling, show label two ≠ 1 by decide]
    rw [this]; rfl

/-- The symbols of the named file: its reference to name 1. -/
def asked_for : GroupNotes.Eager := (⟨4#u32, 0#u32, 0#u32⟩, ⟨spelling one, 0#u64⟩, .StrongReference)
def eager : alloc.vec.Vec GroupNotes.Eager := vec [asked_for]

/-- The entry point of the program, which no file defines. -/
def start_name : GroupNotes.Key := .Owned (vec [9#u8])

/-- The tracker as Bald starts it, with the name of the entry. -/
def tracker : GroupPasses := ⟨⟨[(start_name, bald_resolve_group_growing.SEEN)]⟩, eager, 0#usize, ⟨[]⟩, some ⟨0#usize, alloc.vec.Vec.new _⟩⟩

theorem eager_val : eager.val = [asked_for] := by simp [eager, vec]

theorem follows : Follows (GroupNotes.Puts_off (σ := Unit) eager) where
  visit hg first := GroupNotes.first_pass (by unfold GroupNotes.Ordered; rw [eager_val]; exact List.pairwise_singleton _ _) hg first
  member hg states room := GroupNotes.member_ends hg _ (fun _ => ⟨none, rfl⟩) states room
  still hg run := GroupNotes.member_puts hg run

theorem user_asks : hard user = [⟨user, ⟨1, false⟩, false⟩] := by decide +kernel

theorem listed : GroupTells.Listed num archives [] [user] place eager [(0, user)] (fun _ => ⟨4#u32, 0#u32, 0#u32⟩) (fun _ => [asked_for.2]) where
  whole := by rw [eager_val]; rfl
  each := by
    intro f hf
    cases List.mem_singleton.mp hf
    exact ⟨rfl, List.mem_singleton.mpr rfl, by simp⟩
  all p hp _ := ⟨0, by simp at hp; subst hp; simp⟩
  order := List.pairwise_singleton _ _
  first := by
    intro f hf
    cases List.mem_singleton.mp hf
    exact ⟨⟨(ranks 0 (by decide)).symm, first.1.symm⟩, rfl⟩
  tale := by
    intro f hf
    cases List.mem_singleton.mp hf
    constructor
    · intro d hd
      rw [user_asks] at hd
      cases List.mem_singleton.mp hd
      exact ⟨_, List.mem_singleton.mpr rfl, numbers.1, rfl⟩
    · intro e he _
      cases List.mem_singleton.mp he
      exact ⟨_, by rw [user_asks]; exact List.mem_singleton.mpr rfl, numbers.1.symm⟩
    · intro e he h
      cases List.mem_singleton.mp he
      rcases h with h | h | h <;> cases h

theorem settled : ∀ e ∈ tracker.flags.entries, e.2 = bald_resolve_group_growing.SEEN ∧ GroupCalm.Settled units [user] (num (GroupNotes.text e.1)) := by
  intro e he
  cases List.mem_singleton.mp he
  refine ⟨rfl, .inr fun y ly => ?_⟩
  have ten : num (GroupNotes.text start_name) = 10 := by simp [GroupNotes.text, start_name, vec, num]
  show ¬Provides (num (GroupNotes.text start_name)) y
  rw [ten]
  rcases (lazy_iff y).mp ly with rfl | rfl | rfl
  · exact fun h => absurd ((provides 10).1.mp h) (by decide)
  · exact fun h => absurd ((provides 10).2.1.mp h) (by decide)
  · exact fun h => absurd ((provides 10).2.2.mp h) (by decide)

theorem same_name_ {n m : Slice Std.U8} (h : GroupNotes.Named ScanWitness.names () n m) : m = n := by
  obtain ⟨o, call, rfl⟩ := h
  cases AppendRows.ok_inj call
  rfl

theorem spelled (i : Std.Usize) (o : Object) (r : ServeStep.Member) (ho : archives.member i.val = some o) (hr : members.call () i = ok (some r)) :
    GroupTells.Spelled ScanWitness.names () num archives r o := by
  rcases members_ ho with ⟨ei, rfl⟩ | ⟨ei, rfl⟩ | ⟨ei, rfl⟩
  · cases AppendRows.ok_inj ((call.1 ei).symm.trans hr)
    refine ⟨fun d hd => ?_, fun n hn m named => ?_, fun n hn => ?_⟩
    · rw [hards.1] at hd
      cases List.mem_singleton.mp hd
      exact ⟨spelling two, by simp [row, archives], fun m named => by rw [same_name_ named]; exact numbers.2⟩
    · obtain rfl : n = spelling two := by simpa [row] using hn
      rw [same_name_ named, hards.1]
      exact ⟨_, List.mem_singleton.mpr rfl, numbers.2.symm⟩
    · obtain rfl : n = spelling one := by simpa [row] using hn
      rw [numbers.1]; exact (provides 1).1.mpr rfl
  · cases AppendRows.ok_inj ((call.2.1 ei).symm.trans hr)
    refine ⟨fun d hd => ?_, fun n hn m named => ?_, fun n hn => ?_⟩
    · rw [hards.2.1] at hd; cases hd
    · simp [row] at hn
    · obtain rfl : n = spelling one := by simpa [row] using hn
      rw [numbers.1]; exact (provides 1).2.1.mpr rfl
  · cases AppendRows.ok_inj ((call.2.2 ei).symm.trans hr)
    refine ⟨fun d hd => ?_, fun n hn m named => ?_, fun n hn => ?_⟩
    · rw [hards.2.2] at hd; cases hd
    · simp [row] at hn
    · obtain rfl : n = spelling two := by simpa [row] using hn
      rw [numbers.2]; exact (provides 2).2.2.mpr rfl

/-- **The assumptions of `tracked_loads` hold together**, with the tracker that Bald uses for a group. It says that Bald loads inputs 1 and 3. -/
theorem tracked_pair : ∃ (w u : Waiting) (s' : Kept) (z : Waiting), ScanQueue.waits w = [] ∧
    bald_resolve_extract_drain.wait_for_first_visits (table 0#u8 0#u8) (chosen (.All tracker)) (vec [ask]).deref causes.deref (flags false false false) (scan w) 0#usize = ok (scan u) ∧
      Rounds members ScanWitness.names none () () nothing raise (table 0#u8 0#u8) (begins (.All tracker) u) (table 3#u8 3#u8) s' ∧ s'.scan.pending.pop = ok (none, z) ∧
      At archives (table 3#u8 3#u8) [user, near, last] s'.flags := by
  obtain ⟨w, good, none_, small⟩ := ScanWitness.no_turns
  obtain ⟨u, first_, held, few⟩ := first_turn (g := .All tracker) good none_ small
  have starts_ : GroupNotes.Puts_off (σ := Unit) eager 0 (.All tracker) := ⟨_, _, rfl, rfl, rfl, Nat.zero_le _, Nat.le_refl _⟩
  obtain ⟨s', z, rounds, end_⟩ := loop_ends follows starts_ held few
  have own : (vec [ask]).val = [ask] := by simp [vec]
  obtain ⟨ys, at_, same, sorted⟩ := GroupTells.tracked_loads inputs seat command num_inj listed spelled (quiet follows starts_ held) starts_at no_provider rfl rfl rfl
    (base := tracker) rfl rfl rfl rfl settled rfl first_visits
    (qs := [slot]) own (fun n q h => by
      rcases n with - | n
      · cases h; exact seed
      · simp at h)
    (fun p mp d md _ _ _ _ => by
      simp at mp; subst mp
      have : d = slot.demand := by
        have e : demands .gnu [user] = [slot.demand] := by decide +kernel
        rw [e] at md; simpa using md
      exact ⟨slot, by simp, rfl, this.symm⟩)
    ⟨good, by rw [show (scan w).pending = w from rfl, none_]; exact .refl _, by simp⟩
    ⟨by simp [scan, ScanNames.Fine], fun n h => by obtain ⟨x, hx, -⟩ := h; cases hx⟩ rfl (by rw [own]; rfl) first_ (.inl ⟨rfl, rfl⟩) rounds end_ links
  refine ⟨w, u, s', z, none_, first_, rounds, end_, ?_⟩
  have e : ys = [near, last] := by
    rw [← sorted]; simp [List.filter, show near ≠ user by decide, show last ≠ user by decide]
  rw [e] at at_; exact at_

#print axioms tracked_pair
end PairWitness
