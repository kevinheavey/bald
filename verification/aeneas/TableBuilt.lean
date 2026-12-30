import NameLists
import ScanSeat

/-! The finished table of archive names lists the members that define each name (`Built`). `build_table` fills one shard after another
(`Filled`), puts their slots into one row and joins their lists. `Made` says this, written by hand after `build_table`: its loop
over the files and its threads have no proof. -/
open Aeneas Aeneas.Std Result
open bald_resolve_lazy_shard (Shard Definition)
open NameRow (Key key)
open NameShard (Filled about named)
open NameHeads (rows heads)
open DrainRun (Archives Gives Heads Listed Built)
namespace TableBuilt

abbrev Order := bald_resolve_lazy_shard.bald_resolve_scan_order.ScanOrder
abbrev Meta := bald_resolve_lazy_shard.bald_resolve_lazy_providers.Metadata
abbrev Row := bald_resolve_lazy_shard.bald_resolve_lazy_providers.Provider

/-- The same records as in the translation of the table. -/
def metadata (m : Meta) : bald_resolve_extract_pipeline.bald_resolve_lazy_providers.Metadata := ⟨m.any_member, m.real_member⟩
def provider (p : Row) : bald_resolve_extract_pipeline.bald_resolve_lazy_providers.Provider := ⟨p.member, p.strong⟩

/-- A shard with its slots, its definitions and its lists. -/
structure Part where
  shard : Shard
  slots : List (Option Meta)
  defs : List Definition
  lists : List NameLists.Item

/-- The table `a.base` was made from these parts. `spell` gives the hash and length of a name. -/
structure Made (a : Archives) (o : Order) (spell : Nat → Key) (parts : List Part) : Prop where
  start : o.start = a.base.order.start
  filled : ∀ p ∈ parts, Filled o p.defs p.shard p.slots
  listing : ∀ p ∈ parts, NameLists.Listing p.shard p.lists
  sorted : ∀ p ∈ parts, p.defs.Pairwise fun x y => NameProviders.number x.member ≤ NameProviders.number y.member
  begins : ∀ i p, parts[i]? = some p → p.shard.start.val = ((parts.take i).flatMap (·.slots)).length
  slots : a.base.slots.metadata.val = (parts.flatMap (·.slots)).map (·.map metadata)
  providers : ∀ p ∈ parts, ∀ i ∈ p.lists, ∃ v, ProviderPick.row a.base i.1.val = some v ∧ v.val = i.2.val.map provider
  inside : ∀ p ∈ parts, ∀ d ∈ p.defs, NameProviders.number d.member < o.start.val.length
  /-- Each definition of a name is in one part, and the name's entry is there. -/
  gives : ∀ k, ∃ p ∈ parts, (∀ i, Gives a k i ↔ ∃ d ∈ p.defs, named d = spell k ∧ NameProviders.number d.member = i) ∧
    ∀ e, a.entry k = some e ↔ ∃ x ∈ p.shard.names, key x = spell k ∧ e = ⟨x.ordinal, ()⟩

variable {a : Archives} {o : Order} {spell : Nat → Key} {parts : List Part}

private theorem dup_exact (e : DrainRun.Name) (h : e.dup = ok false) : ¬ NameOrdinals.twice e.ordinal := by
  obtain ⟨⟨⟨x, hx⟩⟩, u⟩ := e
  unfold bald_resolve_extract_pipeline.bald_resolve_lazy_table.EntryRef.dup
    bald_resolve_extract_pipeline.bald_resolve_lazy_buffers.NameOrdinal.dup at h
  simp only [core.num.nonzero.NonZero.get, bind_ok, lift] at h
  have h : (x &&& 2#usize != 0#usize) = false := by simpa using h
  have v : (x &&& 2#usize).val = 2 * (x.val / 2 % 2) := by
    rw [UScalar.val_and]
    show x.val &&& 2 ^ 1 = _
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq, Nat.mul_comm]
    have : x.val / 2 ^ 1 % 2 = 0 ∨ x.val / 2 ^ 1 % 2 = 1 := by omega
    rcases this with e | e <;> simp at e <;> simp [e]
  have z : x &&& 2#usize = 0#usize := by simpa using h
  have z : (x &&& 2#usize).val = 0 := by rw [z]; rfl
  show ¬ x.val / 2 % 2 = 1
  omega

private theorem starts_same (m : Made a o spell parts) {i : Nat} (h : i < o.start.val.length) : DrainRun.starts a i = NameProviders.start o i := by
  show (a.base.order.start.val[i]?.map (·.val)).getD 0 = (o.start.val[i]?.map (·.val)).getD i
  rw [← m.start]
  simp [h]

/-- The place of a part's slots in the table. -/
private theorem slot_at : ∀ (parts : List Part) (i n : Nat) (p : Part), parts[i]? = some p → n < p.slots.length →
    (parts.flatMap (·.slots))[((parts.take i).flatMap (·.slots)).length + n]? = p.slots[n]? := by
  intro parts
  induction parts with
  | nil => intro i n p h; simp at h
  | cons q parts ih =>
    intro i n p h lt
    cases i with
    | zero =>
      cases h
      simp [List.getElem?_append, lt]
    | succ i =>
      have := ih i n p h lt
      rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, List.length_append, Nat.add_assoc,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact this

private theorem about_gives (ds : List Definition) (k : Key) (i : Nat) :
    i ∈ (about ds k).map (·.1) ↔ ∃ d ∈ ds, named d = k ∧ NameProviders.number d.member = i := by
  simp only [about, List.map_map, List.mem_map, List.mem_filter, decide_eq_true_eq, Function.comp]
  constructor
  · rintro ⟨d, ⟨hd, e⟩, rfl⟩; exact ⟨d, hd, e, rfl⟩
  · rintro ⟨d, hd, e, rfl⟩; exact ⟨d, ⟨hd, e⟩, rfl⟩

private theorem heads_same (m : Made a o spell parts) (r : NameHeads.Rowed (NameProviders.start o)) {k : Nat} {p : Part} (hp : p ∈ parts)
    (gives : ∀ i, Gives a k i ↔ ∃ d ∈ p.defs, named d = spell k ∧ NameProviders.number d.member = i) (i : Nat) :
    i ∈ (rows (NameProviders.start o) (about p.defs (spell k))).map (·.1) ↔ Heads a k i := by
  have small : ∀ i, Gives a k i → i < o.start.val.length := fun i h => by
    obtain ⟨d, hd, -, rfl⟩ := (gives i).mp h; exact m.inside p hp d hd
  have same : ∀ i, i ∈ (about p.defs (spell k)).map (·.1) ↔ Gives a k i := fun i => (about_gives _ _ i).trans (gives i).symm
  rw [NameHeads.rows_heads, (NameHeads.heads_exact r _ (NameShard.about_sorted (m.sorted p hp) _)).mem, same]
  constructor
  · rintro ⟨g, first⟩
    refine ⟨g, fun j lt e gj => first j ((same j).mpr gj) lt ?_⟩
    rw [← starts_same m (small j gj), ← starts_same m (small i g)]; exact e
  · rintro ⟨g, first⟩
    refine ⟨g, fun j hj lt e => first j lt ?_ ((same j).mp hj)⟩
    rw [starts_same m (small j ((same j).mp hj)), starts_same m (small i g)]; exact e

/-- The table lists the members that define a name, and says if two members of one archive do. -/
theorem table_lists (m : Made a o spell parts) (r : NameHeads.Rowed (NameProviders.start o)) :
    (∀ k, a.entry k = none → ∀ i, ¬Gives a k i) ∧ (∀ k e, a.entry k = some e → Listed a a.base k e) ∧
      (∀ k e one, a.entry k = some e → ProviderPick.stored a.base e = some one → ∀ i, Gives a k i → ProviderPick.number one.any_member ≤ i) ∧
      ∀ k e, a.entry k = some e → e.dup = ok false → ∀ i j, Gives a k i → Gives a k j → DrainRun.starts a i = DrainRun.starts a j → i = j := by
  refine ⟨fun k none_ i g => ?_, fun k e entry => ?_, fun k e one entry has i gi => ?_, fun k e entry dup i j gi gj same => ?_⟩
  · obtain ⟨p, hp, gives, entries⟩ := m.gives k
    obtain ⟨d, hd, ed, -⟩ := (gives i).mp g
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp (((m.filled p hp).known (spell k)).mpr ⟨d, hd, ed⟩)
    have := (entries ⟨x.ordinal, ()⟩).mpr ⟨x, hx, ex, rfl⟩
    rw [none_] at this; cases this
  all_goals
    obtain ⟨p, hp, gives, entries⟩ := m.gives k
    obtain ⟨x, hx, ex, rfl⟩ := (entries e).mp entry
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨number, md, slot, nm⟩ := (m.filled p hp).at_ n x hn
    rw [ex] at nm
    have sorted := NameShard.about_sorted (m.sorted p hp) (spell k)
    have heads_ := heads_same m r hp gives
  · obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hp
    have lt : n < p.slots.length := (List.getElem?_eq_some_iff.mp slot).1
    have lab : ProviderPick.label (⟨x.ordinal, ()⟩ : DrainRun.Name) = p.shard.start.val + n + 1 := number
    have stored : ProviderPick.stored a.base ⟨x.ordinal, ()⟩ = some (metadata md) := by
      unfold ProviderPick.stored
      rw [lab, Nat.add_sub_cancel, m.slots, List.getElem?_map, m.begins c p hc, slot_at parts c n p hc lt, slot]
      rfl
    refine ⟨by rw [lab]; omega, metadata md, stored, ?_⟩
    by_cases many : 1 < (rows (NameProviders.start o) (about p.defs (spell k))).length
    · have yes : ProviderPick.several (⟨x.ordinal, ()⟩ : DrainRun.Name) = true := decide_eq_true (nm.several.mpr many)
      rw [ite_eq_left yes]
      have li := nm.listed
      rw [ite_eq_left many] at li
      obtain ⟨v, hv, ev⟩ := Option.map_eq_some_iff.mp li
      obtain ⟨i, hi, e1, e2⟩ := (m.listing p hp).has x hx v (by rw [ex]; exact hv)
      obtain ⟨w, found, ew⟩ := m.providers p hp i hi
      have numbers : w.val.map (fun q => ProviderPick.number q.member) = (rows (NameProviders.start o) (about p.defs (spell k))).map (·.1) := by
        rw [← ev, ew, e2, List.map_map, List.map_map]; rfl
      refine ⟨w, ?_, ?_, fun q hq => ?_, fun i hi => ?_⟩
      · rw [← found, e1]; rfl
      · intro c
        rw [c] at numbers
        have := congrArg List.length numbers
        simp only [List.length_map, List.length_nil] at this
        omega
      · exact (heads_ _).mp (numbers ▸ List.mem_map_of_mem (f := fun q => ProviderPick.number q.member) hq)
      · have := (heads_ i).mpr hi
        rw [← numbers] at this
        obtain ⟨q, hq, eq⟩ := List.mem_map.mp this
        exact ⟨q, hq, eq⟩
    · have one : ¬ NameOrdinals.several x.ordinal := fun c => many (nm.several.mp c)
      have no : ProviderPick.several (⟨x.ordinal, ()⟩ : DrainRun.Name) = false := decide_eq_false one
      rw [ite_eq_right (by rw [no]; decide)]
      have lone := (nm.lone r sorted one).1
      rw [lone] at heads_
      exact ⟨(heads_ _).mp (by simp; rfl), fun i hi => by have := (heads_ i).mpr hi; simp at this; exact this⟩
  · obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hp
    have lt : n < p.slots.length := (List.getElem?_eq_some_iff.mp slot).1
    have lab : ProviderPick.label (⟨x.ordinal, ()⟩ : DrainRun.Name) = p.shard.start.val + n + 1 := number
    have stored : ProviderPick.stored a.base ⟨x.ordinal, ()⟩ = some (metadata md) := by
      unfold ProviderPick.stored
      rw [lab, Nat.add_sub_cancel, m.slots, List.getElem?_map, m.begins c p hc, slot_at parts c n p hc lt, slot]
      rfl
    cases Option.some.inj (stored.symm.trans has)
    have mem : i ∈ (about p.defs (spell k)).map (·.1) := (about_gives _ _ i).mpr ((gives i).mp gi)
    have low := nm.first
    cases e : (about p.defs (spell k)).map (·.1) with
    | nil => rw [e] at mem; cases mem
    | cons y ys =>
      rw [e] at mem sorted low
      have low : y = NameProviders.number md.any_member := by simpa using low
      rw [show ProviderPick.number (metadata md).any_member = y from low.symm]
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.mp sorted).1 _ mem
  · have single := fun c => dup_exact _ dup (nm.twice.mpr c)
    have mem : ∀ i, Gives a k i → i ∈ (about p.defs (spell k)).map (·.1) := fun i g => (about_gives _ _ i).mpr ((gives i).mp g)
    have small : ∀ i, Gives a k i → i < o.start.val.length := fun i h => by
      obtain ⟨d, hd, -, rfl⟩ := (gives i).mp h; exact m.inside p hp d hd
    by_contra ne
    rw [starts_same m (small i gi), starts_same m (small j gj)] at same
    exact single ⟨i, mem i gi, j, mem j gj, ne, same⟩

/-- The member that the table has for a name defines it. -/
theorem first_gives (m : Made a o spell parts) {k e one} (entry : a.entry k = some e) (has : ProviderPick.stored a.base e = some one) : Gives a k (ProviderPick.number one.any_member) := by
  obtain ⟨p, hp, gives, entries⟩ := m.gives k
  obtain ⟨x, hx, ex, rfl⟩ := (entries e).mp entry
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨number, md, slot, nm⟩ := (m.filled p hp).at_ n x hn
  rw [ex] at nm
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hp
  have lt : n < p.slots.length := (List.getElem?_eq_some_iff.mp slot).1
  have lab : ProviderPick.label (⟨x.ordinal, ()⟩ : DrainRun.Name) = p.shard.start.val + n + 1 := number
  have stored : ProviderPick.stored a.base ⟨x.ordinal, ()⟩ = some (metadata md) := by
    unfold ProviderPick.stored
    rw [lab, Nat.add_sub_cancel, m.slots, List.getElem?_map, m.begins c p hc, slot_at parts c n p hc lt, slot]
    rfl
  cases Option.some.inj (stored.symm.trans has)
  obtain ⟨d, hd, ed⟩ := ((m.filled p hp).known (spell k)).mp (List.mem_map.mpr ⟨x, hx, ex⟩)
  have mem : NameProviders.number d.member ∈ (about p.defs (spell k)).map (·.1) := (about_gives _ _ _).mpr ⟨d, hd, ed, rfl⟩
  have low := nm.first
  cases e : (about p.defs (spell k)).map (·.1) with
  | nil => rw [e] at mem; cases mem
  | cons y ys =>
    rw [e] at low
    have low : y = NameProviders.number md.any_member := by simpa using low
    rw [show ProviderPick.number (metadata md).any_member = y from low.symm]
    exact (gives y).mpr ((about_gives _ _ _).mp (by rw [e]; exact List.mem_cons_self))

/-- The archives of the scan order that `ScanOrder::new` builds have their members in a row. -/
theorem rowed_exact {rank : Nat → Nat} {α : Type} {arch : Nat → Option α} (same : o.start.val.length = a.base.order.rank.val.length)
    (starts : ∀ i, i < a.base.order.rank.val.length → DrainRun.starts a i = ScanStarts.startsOf rank arch i) (eq : o.start = a.base.order.start) :
    NameHeads.Rowed (NameProviders.start o) := by
  have inner : ∀ i, i < o.start.val.length → NameProviders.start o i = ScanStarts.startsOf rank arch i := by
    intro i h
    rw [← starts i (same ▸ h)]
    show (o.start.val[i]?.map (·.val)).getD i = (a.base.order.start.val[i]?.map (·.val)).getD 0
    rw [← eq]
    simp [h]
  have outer : ∀ i, ¬ i < o.start.val.length → NameProviders.start o i = i := fun i h => by simp [NameProviders.start, Nat.not_lt.mp h]
  refine ⟨fun i => ?_, fun i n h1 h2 => ?_⟩
  · by_cases h : i < o.start.val.length
    · rw [inner i h]; exact ScanStarts.starts_le _ _ _
    · rw [outer i h]
  · by_cases h : i < o.start.val.length
    · rw [inner i h] at h1 ⊢
      rw [inner n (by omega)]
      exact ScanSeat.starts_rows _ _ h1 h2
    · rw [outer i h] at h1
      rw [show n = i by omega]

/-- What the archive scan and the drain assume about the table, for one that `build_table` made. -/
theorem built_exact {rank : Nat → Nat} {arch : Nat → Option Str} (m : Made a o spell parts) (seat : ScanSeat.Built a.base.order rank arch) (plain : a.base.default_guards.entries = [])
    (versions : a.base.default_plain.entries = [])
    (gnu : a.base.order.lld = false)
    (within : ∀ i o, a.file i = some o → i < a.base.order.rank.val.length) (sub : ∀ i o, a.member i = some o → a.file i = some o) :
    Built a a.base :=
  have h := table_lists m (rowed_exact (by rw [m.start]; exact seat.same) seat.starts m.start)
  ⟨plain, versions, ⟨gnu, rfl, seat.same⟩, within, sub, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => rfl⟩

#print axioms first_gives
#print axioms table_lists
#print axioms built_exact
end TableBuilt
