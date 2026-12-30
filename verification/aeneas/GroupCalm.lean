import GroupScan
import ScanStart

/-! `scan_loads` asks that `GroupPasses` skips no visit that an open name needs. Here that follows from what the two functions of
`GroupPasses` do to its notes (`Tracks`). -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen)
open LinkResolve (Object Demand Served Offers Provides Shelf Place Lazy Due Item)
namespace GroupCalm
open GroupTrack GroupScan
open DrainRun AppendRows DrainStep ScanReplay
open ScanTurn (Spot Held)
open ScanVisits (ScanOrder Visit Placed To rankOf startOf due)
open SeedNeeds (Table Entry)
open ServeStep (Member)
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Passes := bald_resolve_group_passes.tracking.GroupTracking (σ := σ)

/-- The first visit to this input. -/
def firstVisit (o : ScanOrder) (i : Nat) : Nat := rankOf o i * 2^96 + startOf o i * 2^32

/-- The named file was read before the end of this visit, or before the command. -/
def Seen (a : Archives) (start : List Object) (u : Option Visit) (p : Object) : Prop :=
  p ∈ start ∨ ∃ v i, u = some v ∧ a.file i = some p ∧ ¬ScanQueue.code v 0 < firstVisit a.base.order i

def later (u : Option Visit) (v : Visit) : Visit := match u with
  | none => v
  | some w => if ScanQueue.code w 0 < ScanQueue.code v 0 then v else w

section
variable {M R : Type} (members : core.ops.function.Fn M Std.Usize (Option Member)) (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))) (m : M) (rename : R)
  (a : Archives) (us : List (List Shelf)) (place : Object → Place) (start reg : List Object)

/-- **What is assumed about `GroupPasses`.** `K g s u` says that `g` has the notes `s` about the files up to the visit `u`. Before
`allows` answers, it notes the named files up to its visit. `extracted` notes a loaded member. The names are those of the archives. -/
structure Tracks (K : Passes (σ := σ) → Notes → Option Visit → Prop) : Prop where
  allows : ∀ {g s u v b g'}, K g s u → bald_resolve_group_passes.tracking.GroupTracking.allows g v = ok (b,g') →
    ∃ ps : List (Object × List (Nat × Event)), K g' (reads (wide a start reg us place) s ps) (some (later u v)) ∧
      (∀ p ∈ ps, Notes_ (wide a start reg us place) (place p.1).time reg p.1 p.2) ∧ (∀ o, (∃ p ∈ ps, p.1 = o) ↔ o ∈ reg ∧ Seen a start (some (later u v)) o ∧ ¬Seen a start u o) ∧
      ps.Pairwise (fun p q => p.1 ≠ q.1 ∧ ¬(place q.1).time.Lt (place p.1).time) ∧
      ∀ i o, a.file i = some o → To a.base.order v i →
        (b = true ↔ (reads (wide a start reg us place) s ps).Made (wide a start reg us place).size (due (wide a start reg us place).size v.pass.val 0 (place o)))
  extracted : ∀ {g s v t row g' live flags} {i : Std.Usize} {o}, K g s (some v) → a.member i.val = some o → members.call m i = ok (some row) → At a t live flags → o ∈ live → To a.base.order v i.val →
    bald_resolve_group_passes.tracking.GroupTracking.extracted names g t (i,v) row.1 row.2.1 row.2.2 rename = ok g' →
    ∃ es, (∀ sweep, Notes_ (wide a start reg us place) (due (wide a start reg us place).size v.pass.val sweep (place o)) live o es) ∧ K g' (es.foldl (Notes.event (wide a start reg us place).size (due (wide a start reg us place).size v.pass.val 0 (place o))) s) (some v)
end

variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {pl : Nat → Place} {start reg : List Object}

/-- What is assumed about the inputs holds for the replay's table. -/
theorem whole {M : Type} {members : core.ops.function.Fn M Std.Usize (Option Member)} {lists : Lists (σ := σ)} {m : M} {raise : Table → Member → Table → Prop}
    (w : Inputs members lists m raise a us place) (seat : Placing a start reg us place pl) (command : ∀ ys, (∀ y ∈ ys, Lazy us y) → Command a start us reg ys place) :
    Whole (wide a start reg us place) where
  right ys h := (command ys h).ordered w.seated w.base h
  small o h := by
    obtain ⟨i, hi⟩ : ∃ i, a.file i = some o := by
      rcases h with ⟨h, out⟩ | h
      · obtain ⟨i, hi⟩ := (command [] (by simp)).files o (List.mem_append_left _ h) out
        exact ⟨_, hi⟩
      · obtain ⟨i, hi⟩ := (w.seated.members o).mp h
        exact ⟨i, w.base.sub _ _ hi⟩
    have := seat.placed.small i (w.base.within _ _ hi)
    rwa [seat.file _ _ hi] at this
  plain o h d hd := (command [] (by simp)).plain o (h.imp id .inl) d (List.mem_filter.mp hd).1
  quiet p mp d hd open_ x := by
    rintro ⟨y, ly, py, -⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hd
    have flat := (command [] (by simp)).plain p (.inl (((command [] (by simp)).named p).mpr (.inl mp))) d h1
    exact (command [] (by simp)).quiet p mp d h1 (by simpa using h2) (fun s => open_ ((served flat).mp s)) y ly ((offers flat).mpr py)
  apart := seat.apart
  early o h d hd served := by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hd
    exact (command (if o ∈ reg then [] else [o]) (by
      split
      · simp
      · intro y my
        cases List.mem_singleton.mp my
        exact h.resolve_left ‹_›)).early o (by split <;> simp [*]) d h1 (by simpa using h2) served

theorem first_code {o : ScanOrder} {i : Nat} (h : i < o.rank.val.length) (same : o.start.val.length = o.rank.val.length) :
    ∃ v : Visit, To o v i ∧ v.pass.val = 0 ∧ ScanQueue.code v 0 = firstVisit o i := by
  have r : rankOf o i = (o.rank.val[i]).val := by simp [rankOf, ScanReach.rankOf, ProviderPick.scan, h]
  have a : startOf o i = (o.start.val[i]'(by omega)).val := by simp [startOf, ScanReach.startOf, ProviderPick.scan, h, same]
  exact ⟨⟨o.rank.val[i], 0#u32, o.start.val[i]'(by omega)⟩, ⟨r.symm, a.symm⟩, rfl, by simp [ScanQueue.code, firstVisit, r, a]⟩

/-- A named file and a member lie on different shelves. So the member is looked at after the file is read, or before. -/
theorem read_order (placed : Placed a.base.order (wide a start reg us place).size pl) (seat : ∀ i o, a.file i = some o → pl i = place o) (within : ∀ i o, a.file i = some o → i < a.base.order.rank.val.length)
    {p : Object} {i j : Nat} {v : Visit} (hp : a.file i = some p) (hj : j < a.base.order.rank.val.length) (to_ : To a.base.order v j) (sweep : Nat)
    (differ : (place p).unit = (pl j).unit → (place p).shelf ≠ (pl j).shelf) :
    if ScanQueue.code v 0 < firstVisit a.base.order i then (due (wide a start reg us place).size v.pass.val sweep (pl j)).Lt (place p).time
    else (place p).time.Lt (due (wide a start reg us place).size v.pass.val sweep (pl j)) := by
  have hi := within _ _ hp
  obtain ⟨vp, tp, p0, cp⟩ := first_code hi placed.same
  have one := ScanVisits.code_order placed hj hi to_ tp 0#u32 0#u32
  have two := ScanVisits.code_order placed hi hj tp to_ 0#u32 0#u32
  have sp := placed.small i hi
  rw [seat _ _ hp, p0] at one two
  rw [seat _ _ hp] at sp
  change (ScanQueue.code v 0 < _ ∨ (ScanQueue.code v 0 = _ ∧ _)) ↔ _ at one
  change (_ < ScanQueue.code v 0 ∨ (_ = ScanQueue.code v 0 ∧ _)) ↔ _ at two
  change (ScanQueue.code v 0 < ScanQueue.code vp 0 ∨ (ScanQueue.code v 0 = ScanQueue.code vp 0 ∧ _)) ↔ _ at one
  change (ScanQueue.code vp 0 < ScanQueue.code v 0 ∨ (ScanQueue.code vp 0 = ScanQueue.code v 0 ∧ _)) ↔ _ at two
  rw [cp] at one two
  -- The two looks are at different shelves, so the sweep does not matter.
  have sj := placed.small j hj
  have apart : (place p).unit = (pl j).unit → (place p).shelf ≠ v.pass.val * (wide a start reg us place).size (pl j).unit + (pl j).shelf := fun u e => by
    refine differ u ?_
    rw [u] at sp
    have := congrArg (· % (wide a start reg us place).size (pl j).unit) e
    rwa [Nat.mod_eq_of_lt sp, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt sj] at this
  simp only [due, Due.Lt, LinkResolve.Place.time, Nat.zero_mul, Nat.zero_add] at one two ⊢
  generalize v.pass.val * (wide a start reg us place).size (pl j).unit = n at one two apart ⊢
  have z : (0#u32 : Std.U32).val = 0 := rfl
  rw [z] at one two
  split
  · rename_i lt
    have := one.mp (.inl lt)
    omega
  · rename_i ge
    have : ¬((pl j).unit < (place p).unit ∨ (pl j).unit = (place p).unit ∧ n + (pl j).shelf < (place p).shelf) := fun h => ge (by
      rcases one.mpr (by omega) with h | ⟨h, _⟩
      · exact h
      · exfalso
        have := two.mp
        have same : v = vp := (ScanTurn.code_inj (s := 0#u32) (t := 0#u32) (h.trans cp.symm)).1
        subst same
        have r : rankOf a.base.order i = rankOf a.base.order j := tp.1.symm.trans to_.1
        have s : startOf a.base.order i = startOf a.base.order j := tp.2.symm.trans to_.2
        have u1 := placed.unit i j hi hj
        have u2 := placed.unit j i hj hi
        have s1 := placed.shelf i j hi hj r
        have s2 := placed.shelf j i hj hi r.symm
        rw [seat _ _ hp] at u1 u2 s1 s2
        exact differ (by omega) (by omega))
    omega
end GroupCalm
