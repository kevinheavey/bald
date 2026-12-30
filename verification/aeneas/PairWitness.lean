import ScanWitness

/-! A second link for `scan_loads`, with what every static C program has: a name that two archives have, and a member that asks for a
name. A named file asks for name 1. Input 1, an archive of its own, defines it and asks for name 2. Inputs 2 and 3 are the next
archive. They define names 1 and 2. Last comes a library, input 4, which has both names. All are in one group. GNU ld comes to each archive before
it reads the library, so the scan loads inputs 1 and 3. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_lazy_table bald_resolve_extract_pipeline.bald_resolve_lazy_providers
open LinkResolve (Object Defn Demand Served Offers Provides Shelf Place Lazy demands)
namespace PairWitness
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open DrainRun DrainStep ScanReplay
open ProviderPick (number several label)
open ScanWitness (vec mem nameRef pair spelt define object)

def user : Object := object 0 [] [⟨1, false⟩]
def near : Object := object 1 [define 1] [⟨2, false⟩]
def far : Object := object 2 [define 1] []
def last : Object := object 3 [define 2] []
def lib : Object := object 4 [define 1, define 2] []
/-- The named files. -/
abbrev named : List Object := [user, lib]

def units : List (List Shelf) := [[⟨true, [user]⟩, ⟨false, [near]⟩, ⟨false, [far, last]⟩, ⟨true, [lib]⟩]]
def place (o : Object) : Place := if o = user then ⟨0, 0, 0⟩ else if o = near then ⟨0, 1, 0⟩ else if o = far then ⟨0, 2, 0⟩ else if o = lib then ⟨0, 3, 0⟩ else ⟨0, 2, 1⟩
def spot (i : Nat) : Place := if i = 0 then ⟨0, 0, 0⟩ else if i = 1 then ⟨0, 1, 0⟩ else if i = 2 then ⟨0, 2, 0⟩ else if i = 4 then ⟨0, 3, 0⟩ else ⟨0, 2, 1⟩

def one : EntryRef := nameRef 5#usize
def two : EntryRef := nameRef 8#usize

def order : bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder :=
  ⟨vec [5#u32, 5#u32, 5#u32, 5#u32, 5#u32], none, vec [], vec [0#u32, 1#u32, 2#u32, 2#u32, 3#u32], false, false, false, false⟩

def providers : Slice Provider := Slice.from [⟨mem 2#u32, some (mem 2#u32)⟩, ⟨mem 3#u32, some (mem 3#u32)⟩] (by simp only [List.length_cons, List.length_nil]; scalar_tac)

/-- The table with the strongest definition of each name. -/
def table (first second : Std.U8) : LazyTable where
  default_guards := ⟨[]⟩
  default_plain := ⟨[]⟩
  plain_versions := ⟨[]⟩
  queries := none
  slots := ⟨vec [pair first, pair second], vec [some ⟨mem 2#u32, some (mem 2#u32)⟩, some ⟨mem 4#u32, some (mem 4#u32)⟩]⟩
  shards := vec []
  key_ranges := none
  shard_mask := 0#usize
  bloom := vec []
  providers := ⟨[(1#usize, providers)]⟩
  later_definers := none
  order := order

/-- What `note_group_shadow` writes down for this library: it is the first file behind an archive with the name, and no object is. -/
def noted (i : Std.Usize) : Array Std.Usize 2#usize := Array.make 2#usize [i, core.num.Usize.MAX]
def shadows : GroupShadow.Shaded := ⟨[(1#usize, noted 4#usize), (2#usize, noted 4#usize)]⟩

def archives : Archives where
  base := table 0#u8 0#u8
  file i := if i = 0 then some user else if i = 1 then some near else if i = 2 then some far else if i = 3 then some last else if i = 4 then some lib else none
  member i := if i = 1 then some near else if i = 2 then some far else if i = 3 then some last else none
  entry k := if k = 1 then some one else if k = 2 then some two else none

theorem lazy_iff (o : Object) : Lazy units o ↔ o = near ∨ o = far ∨ o = last := by
  simp [Lazy, units]

theorem command (xs : List Object) (all : ∀ y ∈ xs, Lazy units y) : ScanLate.Line archives [] units named xs place where
  distinct := by decide
  named o := by simp [units]
  placed k u j b r o hu hb hr := by
    rcases k with - | k
    · simp [units] at hu
      subst hu
      rcases j with - | - | - | j
      · simp at hb; subst hb
        rcases r with - | r
        · simp at hr; subst hr; rfl
        · simp at hr
      · simp at hb; subst hb
        rcases r with - | r
        · simp at hr; subst hr; rfl
        · simp at hr
      · simp at hb; subst hb
        rcases r with - | - | r
        · simp at hr; subst hr; rfl
        · simp at hr; subst hr; rfl
        · simp at hr
      · rcases j with - | j
        · simp at hb; subst hb
          rcases r with - | r
          · simp at hr; subst hr; rfl
          · simp at hr
        · simp at hb
    · simp [units] at hu
  files o ho _ := by
    rcases List.mem_append.mp ho with h | h
    · simp at h
      rcases h with rfl | rfl
      · exact ⟨0#usize, rfl⟩
      · exact ⟨4#usize, rfl⟩
    · rcases (lazy_iff o).mp (all o h) with rfl | rfl | rfl
      · exact ⟨1#usize, rfl⟩
      · exact ⟨2#usize, rfl⟩
      · exact ⟨3#usize, rfl⟩
  plain o ho := by
    have : (o = user ∨ o = lib) ∨ o = near ∨ o = far ∨ o = last := by
      rcases ho with h | h | h
      · simp at h; exact .inl h
      · exact .inr ((lazy_iff o).mp h)
      · exact .inr ((lazy_iff o).mp (all o h))
    rcases this with (rfl | rfl) | rfl | rfl | rfl <;> decide
  quiet p hp := by cases hp

theorem entries {k : Nat} {e : Name} (h : archives.entry k = some e) : (k = 1 ∧ e = one) ∨ (k = 2 ∧ e = two) := by
  simp only [archives] at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · split at h
    · cases h; exact .inr ⟨by assumption, rfl⟩
    · cases h

theorem members_ {i : Nat} {p : Object} (h : archives.member i = some p) : (i = 1 ∧ p = near) ∨ (i = 2 ∧ p = far) ∨ (i = 3 ∧ p = last) := by
  simp only [archives] at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · split at h
    · cases h; exact .inr (.inl ⟨by assumption, rfl⟩)
    · split at h
      · cases h; exact .inr (.inr ⟨by assumption, rfl⟩)
      · cases h

theorem files {i : Nat} {p : Object} (h : archives.file i = some p) :
    (i = 0 ∧ p = user) ∨ (i = 1 ∧ p = near) ∨ (i = 2 ∧ p = far) ∨ (i = 3 ∧ p = last) ∨ (i = 4 ∧ p = lib) := by
  by_cases z : i = 0
  · subst z; cases h; exact .inl ⟨rfl, rfl⟩
  by_cases f : i = 4
  · subst f; cases h; exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  · rcases members_ (by simpa [archives, z, f] using h) with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))

theorem provides (k : Nat) : (Provides k near ↔ k = 1) ∧ (Provides k far ↔ k = 1) ∧ (Provides k last ↔ k = 2) := by
  simp [Provides, near, far, last, object, define, eq_comm]

theorem gives (k i : Nat) : Gives archives k i ↔ (k = 1 ∧ (i = 1 ∨ i = 2)) ∨ (k = 2 ∧ i = 3) := by
  constructor
  · rintro ⟨p, hp, g⟩
    rcases members_ hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨(provides k).1.mp g, .inl rfl⟩
    · exact .inl ⟨(provides k).2.1.mp g, .inr rfl⟩
    · exact .inr ⟨(provides k).2.2.mp g, rfl⟩
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨near, rfl, (provides 1).1.mpr rfl⟩
    · exact ⟨far, rfl, (provides 1).2.1.mpr rfl⟩
    · exact ⟨last, rfl, (provides 2).2.2.mpr rfl⟩

theorem ranks (i : Nat) (h : i < 5) : ScanReach.rankOf (ProviderPick.scan order) i = 5 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [ScanReach.rankOf, ProviderPick.scan, order, vec]
theorem first : ScanReach.startOf (ProviderPick.scan order) 0 = 0 ∧ ScanReach.startOf (ProviderPick.scan order) 1 = 1 ∧
    ScanReach.startOf (ProviderPick.scan order) 2 = 2 ∧ ScanReach.startOf (ProviderPick.scan order) 3 = 2 ∧ ScanReach.startOf (ProviderPick.scan order) 4 = 3 := by
  simp [ScanReach.startOf, ProviderPick.scan, order, vec]
theorem places : place user = ⟨0, 0, 0⟩ ∧ place near = ⟨0, 1, 0⟩ ∧ place far = ⟨0, 2, 0⟩ ∧ place last = ⟨0, 2, 1⟩ ∧ place lib = ⟨0, 3, 0⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem length_ : order.rank.val.length = 5 ∧ order.start.val.length = 5 := by simp [order, vec]

theorem seated : Seated archives units place where
  members o := by
    rw [lazy_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨i, h⟩
      rcases members_ h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  unit i j p q hi hj := by
    show ScanReach.rankOf (ProviderPick.scan order) i < ScanReach.rankOf (ProviderPick.scan order) j ↔ _
    have few {n o} (h : archives.file n = some o) : n < 5 := by rcases files h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    rw [ranks i (few hi), ranks j (few hj)]
    rcases files hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases files hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [places]
  shelf i j p q hi hj _ := by
    show ScanReach.startOf (ProviderPick.scan order) i = ScanReach.startOf (ProviderPick.scan order) j ↔ _
    rcases files hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases files hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [first, places]
  index i j p q hi hj := by
    rcases files hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases files hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Place.Lt, places]
  within i j p q hi hj _ := by
    rcases files hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases files hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [places]

theorem ready (x y : Std.U8) : ProviderPick.Ready (table x y) 5 := ⟨rfl, length_.1, length_.2⟩

/-- Which of two inputs the scan comes to first. -/
theorem sooner (r a b : Nat) (_ : r < 5) (ha : a < 5) (hb : b < 5) : ProviderPick.Sooner (table 0#u8 0#u8) r a b ↔
    ScanReach.Less (ProviderPick.scan order) r a b :=
  (ScanReach.less_before (ProviderPick.scan order) r a b (by show _ < order.rank.val.length; rw [length_.1]; exact ha)
    (by show _ < order.rank.val.length; rw [length_.1]; exact hb)).symm

/-- For name 1, the first two files pick input 1. The two after them pick the member of their own archive. The library is behind it, and
the next pass of the group starts at input 1. -/
theorem pick_one (x y : Std.U8) (i : Std.Usize) (h : i.val < 5) : (table x y).pick one i = ok (if i.val < 2 ∨ i.val = 4 then mem 2#u32 else mem 3#u32) := by
  obtain ⟨m, run, ⟨p, hp, e⟩, least⟩ := ProviderPick.pick_first (t := table x y) (ready x y) rfl (e := one) (meta_ := ⟨mem 2#u32, some (mem 2#u32)⟩)
    (by simp [ProviderPick.stored, table, vec, label, nameRef, one]) (by decide) (by decide) i h (ps := providers)
    (by simp [ProviderPick.row, table, label, nameRef, one]) (by simp [providers]) (by
      intro p hp
      simp only [providers, Slice.from_val, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide)
  rw [run]
  have few : m = mem 2#u32 ∨ m = mem 3#u32 := by
    simp only [providers, Slice.from_val, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inl e.symm
    · exact .inr e.symm
  have apart : mem 2#u32 ≠ mem 3#u32 := fun h => absurd (congrArg number h) (by decide)
  have near_ := least ⟨mem 2#u32, some (mem 2#u32)⟩ (by simp [providers])
  have far_ := least ⟨mem 3#u32, some (mem 3#u32)⟩ (by simp [providers])
  have cases_ : i.val = 0 ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 2 ∨ i.val = 3 := by omega
  refine congrArg ok ?_
  rcases few with rfl | rfl
  · by_contra bad
    have late : ¬(i.val < 2 ∨ i.val = 4) := fun lt => bad (by rw [ite_eq_left lt])
    have := (sooner i.val 1 2 h (by decide) (by decide)).mp (far_.resolve_left apart.symm)
    rcases cases_ with e | e | e | e | e
    · omega
    · omega
    · omega
    all_goals rw [e] at this; simp [ScanReach.Less, ScanReach.group, ScanReach.Ahead, first, ranks] at this
  · by_contra bad
    have early : i.val < 2 ∨ i.val = 4 := by
      by_contra lt
      exact bad (by rw [ite_eq_right lt])
    have := (sooner i.val 2 1 h (by decide) (by decide)).mp (near_.resolve_left apart)
    rcases cases_ with e | e | e | e | e
    · rw [e] at this; simp [ScanReach.Less, ScanReach.group, ScanReach.Ahead, first, ranks] at this
    · rw [e] at this; simp [ScanReach.Less, ScanReach.group, ScanReach.Ahead, first, ranks] at this
    · rw [e] at this; simp [ScanReach.Less, ScanReach.group, ScanReach.Ahead, first, ranks] at this
    all_goals omega

theorem pick_two (x y : Std.U8) (i : Std.Usize) : (table x y).pick two i = ok (mem 4#u32) :=
  (ProviderPick.pick_only (t := table x y) (e := two) (m := ⟨mem 4#u32, some (mem 4#u32)⟩) (by simp [ProviderPick.stored, table, vec, label, nameRef, two])
    (by decide) (by decide) i).1

theorem heads (k i : Nat) : Heads archives k i ↔ Gives archives k i := by
  refine ⟨fun h => h.1, fun g => ⟨g, fun j lt same gj => ?_⟩⟩
  have starts_ (n : Nat) : starts archives n = ScanReach.startOf (ProviderPick.scan order) n := rfl
  rcases (gives k i).mp g with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> rcases (gives _ _).mp gj with ⟨h, rfl | rfl⟩ | ⟨h, rfl⟩ <;>
    first | omega | (rw [starts_, starts_] at same; simp [first] at same)

/-- No shared library has a name of the link. -/
theorem unshared : SeedNeeds.Unshared archives.base two := by
  intro r s h
  simp [archives, table, vec, nameRef, one, two, pair] at h
  omega

theorem built (x y : Std.U8) : Built archives (table x y) where
  plain := rfl
  versions := rfl
  ready := by show ProviderPick.Ready _ order.rank.val.length; rw [length_.1]; exact ready x y
  within i o h := by
    show i < order.rank.val.length
    rw [length_.1]
    rcases files h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  sub i o h := by rcases members_ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  missing k none_ i g := by
    rcases (gives k i).mp g with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases none_
  listed k e h := by
    rcases entries h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, ⟨mem 2#u32, some (mem 2#u32)⟩, by simp [ProviderPick.stored, table, vec, label, nameRef, one], ?_⟩
      rw [ite_eq_left (by decide)]
      refine ⟨providers, by simp [ProviderPick.row, table, label, nameRef, one], by simp [providers], fun p hp => ?_, fun i h => ?_⟩
      · simp only [providers, Slice.from_val, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact (heads _ _).mpr ((gives _ _).mpr (.inl ⟨rfl, .inl rfl⟩))
        · exact (heads _ _).mpr ((gives _ _).mpr (.inl ⟨rfl, .inr rfl⟩))
      · rcases (gives _ _).mp h.1 with ⟨-, rfl | rfl⟩ | ⟨c, -⟩
        · exact ⟨_, by simp only [providers, Slice.from_val]; exact .head _, rfl⟩
        · exact ⟨_, by simp only [providers, Slice.from_val]; exact .tail _ (.head _), rfl⟩
        · cases c
    · refine ⟨by decide, ⟨mem 4#u32, some (mem 4#u32)⟩, by simp [ProviderPick.stored, table, vec, label, nameRef, two], ?_⟩
      rw [ite_eq_right (by decide)]
      refine ⟨(heads _ _).mpr ((gives _ _).mpr (.inr ⟨rfl, rfl⟩)), fun i h => ?_⟩
      rcases (gives _ _).mp h.1 with ⟨c, -⟩ | ⟨-, rfl⟩
      · cases c
      · rfl
  least k e m he hm i g := by
    rcases entries he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hm <;> rcases (gives _ _).mp g with ⟨h, rfl | rfl⟩ | ⟨h, rfl⟩ <;> first | decide | cases h
  twins k e _ _ i j gi gj same := by
    have starts_ (n : Nat) : starts archives n = ScanReach.startOf (ProviderPick.scan order) n := rfl
    rw [starts_, starts_] at same
    rcases (gives _ _).mp gi with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> rcases (gives _ _).mp gj with ⟨h, rfl | rfl⟩ | ⟨h, rfl⟩ <;>
      first | rfl | (exfalso; simp [first] at same; done) | cases h
  order := rfl
  shared k e he := by
    refine iff_of_true (fun r s h => ?_) fun r s h => ?_ <;> rcases entries he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [archives, table, vec, nameRef, one, two, pair] at h <;> omega
  steady k e i p he hp := by
    have lt : i.val < 5 := by rcases files hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    rcases entries he with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact (pick_one x y i lt).trans (pick_one _ _ i lt).symm
    · exact (pick_two x y i).trans (pick_two _ _ i).symm

theorem distinct : Distinct archives := by
  intro k n e f he hf same
  rcases entries he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases entries hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd same (by decide)

def flags (x y z : Bool) : Slice Bool := Slice.from [true, x, y, z, true] (by simp only [List.length_cons, List.length_nil]; scalar_tac)

theorem five_files {i : Nat} (h : i < 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

theorem starts_at : At archives (table 0#u8 0#u8) [user] (flags false false false) where
  toBuilt := built _ _
  bytes k q h := by
    rcases entries h with ⟨rfl, e⟩ | ⟨rfl, e⟩
    all_goals
      unfold SeedNeeds.Records SeedNeeds.bytes
      rw [show SeedNeeds.label q = label q.entry from rfl, e]
      refine ⟨by decide, _, 0, ?_, Nat.max_eq_left (Nat.zero_le _)⟩
      simp [table, vec, label, nameRef, one, two, pair, SeedNeeds.strongest, user, object]
  inside i o h := by rcases members_ h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [flags]
  flag i o h := by rcases members_ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [flags, user, near, far, last, object]

theorem spots : spot 0 = ⟨0, 0, 0⟩ ∧ spot 1 = ⟨0, 1, 0⟩ ∧ spot 2 = ⟨0, 2, 0⟩ ∧ spot 3 = ⟨0, 2, 1⟩ ∧ spot 4 = ⟨0, 3, 0⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem seat : Placing archives [] named units place spot where
  placed := by
    have few {n} (h : n < order.rank.val.length) : n < 5 := by rwa [length_.1] at h
    refine ⟨length_.2.trans length_.1.symm, fun i h => ?_, fun i j hi hj => ?_, fun i j hi hj _ => ?_, fun i j hi hj _ s => ?_⟩
    · have size : (wide archives [] named units place).size 0 = 4 := by simp [LinkResolve.Table.size, wide, units]
      rcases five_files (few h) with rfl | rfl | rfl | rfl | rfl <;> simp only [spots] <;> rw [size] <;> decide
    · change ScanReach.rankOf (ProviderPick.scan order) i < ScanReach.rankOf (ProviderPick.scan order) j ↔ _
      rw [ranks i (few hi), ranks j (few hj)]
      rcases five_files (few hi) with rfl | rfl | rfl | rfl | rfl <;> rcases five_files (few hj) with rfl | rfl | rfl | rfl | rfl <;> simp [spots]
    · change ScanReach.startOf (ProviderPick.scan order) i < ScanReach.startOf (ProviderPick.scan order) j ↔ _
      rcases five_files (few hi) with rfl | rfl | rfl | rfl | rfl <;> rcases five_files (few hj) with rfl | rfl | rfl | rfl | rfl <;> simp [first, spots]
    · change ScanReach.startOf (ProviderPick.scan order) i = ScanReach.startOf (ProviderPick.scan order) j at s
      rcases five_files (few hi) with rfl | rfl | rfl | rfl | rfl <;> rcases five_files (few hj) with rfl | rfl | rfl | rfl | rfl <;> simp [first, spots] at s ⊢
  file i o h := by rcases files h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  small := by show order.rank.val.length < _; rw [length_.1]; decide
  rowed i j n h1 h2 hj same := by
    change ScanReach.startOf (ProviderPick.scan order) i = ScanReach.startOf (ProviderPick.scan order) j at same
    show ScanReach.startOf (ProviderPick.scan order) n = ScanReach.startOf (ProviderPick.scan order) i
    have hj' : j < 5 := by have : j < order.rank.val.length := hj; rwa [length_.1] at this
    rcases five_files hj' with rfl | rfl | rfl | rfl | rfl <;> rcases five_files (show i < 5 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      rcases five_files (show n < 5 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp [first] at same ⊢ <;> omega
  apart o h m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> rcases (lazy_iff _).mp h with e | e | e <;> exact absurd e (by decide)

/-! What the members have in their rows. -/

abbrev Row := ServeStep.Member
abbrev Symbol := bald_input_facts.member.LazySym
/-- How the two names are spelled. -/
def spelling (e : EntryRef) : Slice Std.U8 := Slice.from [if label e = 1 then 0#u8 else 1#u8] (by simp only [List.length_cons, List.length_nil]; scalar_tac)
/-- A definition, and for input 1 a reference behind it. -/
def row (e : EntryRef) (asks : List EntryRef) (h : asks.length < 2 := by decide) : Row :=
  (Slice.from (.StrongDef (spelling e) :: asks.map fun a => .StrongUndef (spelling a)) (by simp only [List.length_cons, List.length_map]; scalar_tac), Slice.from [] (by scalar_tac),
    Slice.from (some e :: asks.map some) (by simp only [List.length_cons, List.length_map]; scalar_tac))
def rowOf (i : Std.Usize) : Option Row :=
  if i.val = 1 then some (row one [two]) else if i.val = 2 then some (row one []) else if i.val = 3 then some (row two []) else none
def members : core.ops.function.Fn Unit Std.Usize (Option Row) :=
  ⟨⟨⟨fun _ i => ok (rowOf i)⟩, fun f i => ok (rowOf i, f)⟩, fun _ i => ok (rowOf i)⟩

/-- The table after a member is loaded has the strongest definitions of the loaded files. -/
def raise (t : LazyTable) (r : Row) (later : LazyTable) : Prop := ∀ live (flags flags' : Slice Bool) (i : Std.Usize) (o : Object), At archives t live flags →
  archives.member i.val = some o → members.call () i = ok (some r) → flags'.val = flags.val.set i.val true → At archives later (live ++ [o]) flags'

theorem rows_ {i : Std.Usize} {r : Row} (h : members.call () i = ok (some r)) :
    (i.val = 1 ∧ r = row one [two]) ∨ (i.val = 2 ∧ r = row one []) ∨ (i.val = 3 ∧ r = row two []) := by
  have h : rowOf i = some r := AppendRows.ok_inj h
  unfold rowOf at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · split at h
    · cases h; exact .inr (.inl ⟨by assumption, rfl⟩)
    · split at h
      · cases h; exact .inr (.inr ⟨by assumption, rfl⟩)
      · cases h

theorem call {i : Std.Usize} : (i.val = 1 → members.call () i = ok (some (row one [two]))) ∧ (i.val = 2 → members.call () i = ok (some (row one []))) ∧
    (i.val = 3 → members.call () i = ok (some (row two []))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> show ok (rowOf i) = _ <;> simp [rowOf, h]

/-- The flags and the key of the two names. -/
theorem names_ : (several one = true ∧ one.multi = ok true ∧ one.dup = ok false ∧ one.key = ok 1#usize) ∧
    (several two = false ∧ two.multi = ok false ∧ two.dup = ok false ∧ two.key = ok 2#usize) := by
  have key_ (e : EntryRef) (n : Std.Usize) (h : label e = n.val) : e.key = ok n := by
    obtain ⟨k, run, ek⟩ := ProviderPick.key_exact e
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (ek.trans h))
  exact ⟨⟨by decide, (ProviderPick.multi_exact _).trans (congrArg ok (by decide)), ScanWitness.never_twice _ _ (by decide), key_ _ _ (by decide)⟩,
    ⟨by decide, (ProviderPick.multi_exact _).trans (congrArg ok (by decide)), ScanWitness.never_twice _ _ (by decide), key_ _ _ (by decide)⟩⟩

theorem hards : hard near = [⟨near, ⟨2, false⟩, false⟩] ∧ hard far = [] ∧ hard last = [] := by decide +kernel

theorem once_ {k : Nat} {e : Name} (h : archives.entry k = some e) : e.dup = ok false := by
  rcases entries h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact names_.1.2.2.1
  · exact names_.2.2.2.1

/-- What a member writes down: its definition, if several archives have the name. -/
theorem written (t : LazyTable) (e : EntryRef) (asks : List EntryRef) (h : asks.length < 2) (known : e = one ∨ e = two) {es}
    (w : ScanReplay.Written t (row e asks h) none es) : es = if several e then [(e, Definition.Real)] else [] := by
  obtain ⟨ls, all, rfl⟩ := w
  have own : ScanRecord.rowNames t (.StrongDef (spelling e), some e) = ok (if several e then [(e, Definition.Real)] else []) := by
    have want : ScanRecord.wants e Definition.Real = ok (if several e then [(e, Definition.Real)] else []) := by
      unfold ScanRecord.wants
      rcases known with rfl | rfl
      · exact (Straight.pass names_.1.2.1 _).trans rfl
      · refine (Straight.pass names_.2.2.1 _).trans ?_
        refine (Straight.pass names_.2.2.2.1 _).trans ?_
        rfl
    unfold ScanRecord.rowNames
    refine (Straight.pass (x := some Definition.Real) rfl _).trans ?_
    refine (Straight.pass want _).trans ?_
    exact (Straight.pass (x := none) rfl _).trans rfl
  have ask (e : EntryRef) : ScanRecord.rowNames t (.StrongUndef (spelling e), some e) = ok [] := by
    unfold ScanRecord.rowNames
    exact (Straight.pass (x := none) rfl _).trans rfl
  rcases asks with - | ⟨a, - | ⟨b, bs⟩⟩
  · have zip : (row e [] h).1.val.zip (row e [] h).2.2.val = [(.StrongDef (spelling e), some e)] := by simp [row]
    rw [zip] at all
    cases all with
    | cons h1 rest =>
      cases rest
      cases AppendRows.ok_inj (own.symm.trans h1)
      simp
  · have zip : (row e [a] h).1.val.zip (row e [a] h).2.2.val = [(.StrongDef (spelling e), some e), (.StrongUndef (spelling a), some a)] := by simp [row]
    rw [zip] at all
    cases all with
    | cons h1 rest =>
      cases rest with
      | cons h2 rest =>
        cases rest
        cases AppendRows.ok_inj (own.symm.trans h1)
        cases AppendRows.ok_inj ((ask a).symm.trans h2)
        simp
  · simp at h

theorem reads_row (e : EntryRef) (asks : List EntryRef) (h : asks.length < 2) (ds : List Demand) (same : asks.map some = ds.map fun d => archives.entry d.ref.key)
    (l : List Std.Usize) (rows : l.map (·.val) = ScanAppend.rowsOf (row e asks h) none) : AppendRows.Reads archives (row e asks h).1 (row e asks h).2.1 (row e asks h).2.2 l ds := by
  rcases asks with - | ⟨a, - | ⟨b, bs⟩⟩
  · have : ScanAppend.rowsOf (row e [] h) none = [0] := by simp [ScanAppend.rowsOf, row]
    rw [this] at rows
    rcases ds with - | ⟨d, ds⟩
    · rcases l with - | ⟨r, - | ⟨r', l⟩⟩
      · simp at rows
      · have : r = 0#usize := UScalar.eq_of_val_eq (by simpa using rows)
        subst this
        exact .skip (x := .StrongDef (spelling e)) (o := some e) (by simp [Slice.index_usize, row]) trivial (by simp [Slice.index_usize, row]) .nil
      · simp at rows
    · simp at same
  · have : ScanAppend.rowsOf (row e [a] h) none = [0, 1] := by simp [ScanAppend.rowsOf, row, List.range, List.range.loop]
    rw [this] at rows
    rcases ds with - | ⟨d, - | ⟨d', ds⟩⟩
    · simp at same
    · have mine : archives.entry d.ref.key = some a := by simpa using same.symm
      rcases l with - | ⟨r, - | ⟨r', - | ⟨r'', l⟩⟩⟩
      · simp at rows
      · simp at rows
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at rows
        have e0 : r = 0#usize := UScalar.eq_of_val_eq rows.1
        have e1 : r' = 1#usize := UScalar.eq_of_val_eq rows.2
        subst e0; subst e1
        exact .skip (x := .StrongDef (spelling e)) (o := some e) (by simp [Slice.index_usize, row]) trivial (by simp [Slice.index_usize, row])
          (.ask (spelt := spelling a) (by simp [Slice.index_usize, row]) (by rw [mine]; simp [Slice.index_usize, row]) (fun h => by obtain ⟨m, hm, -⟩ := h; simp [row] at hm) .nil)
      · simp at rows
    · simp at same
  · simp at h

/-- Which names the member's row defines. -/
theorem defines (i u : Std.Usize) (e : EntryRef) (asks : List EntryRef) (h : asks.length < 2) (there : members.call () i = ok (some (row e asks h))) :
    SegmentClaims.Defines members () i u ↔ e.key = ok u := by
  constructor
  · rintro ⟨r, hr, n, x, e', h1, def_, h3, h4⟩
    cases Option.some.inj (AppendRows.ok_inj (hr.symm.trans there))
    rcases n with - | n
    · have : e' = e := by simpa [row] using h3.symm
      rw [← this]; exact h4
    · obtain ⟨a, this⟩ : ∃ a, x = .StrongUndef (spelling a) := by
        simp only [row, Slice.from_val, List.getElem?_cons_succ, List.getElem?_map] at h1
        cases g : asks[n]? with
        | none => rw [g] at h1; cases h1
        | some a => rw [g] at h1; exact ⟨a, (Option.some.inj h1).symm⟩
      subst this; cases def_
  · intro k
    exact ⟨_, there, 0, .StrongDef (spelling e), e, by simp [row], trivial, by simp [row], k⟩

/-- Each member with its row and the one name that it defines. -/
theorem member_row {i : Std.Usize} {o : Object} (ho : archives.member i.val = some o) : ∃ e asks h k, members.call () i = ok (some (row e asks h)) ∧
    archives.entry k = some e ∧ (∀ n, Provides n o ↔ n = k) ∧ asks.map some = (hard o).map fun d => archives.entry d.ref.key := by
  rcases members_ ho with ⟨ei, rfl⟩ | ⟨ei, rfl⟩ | ⟨ei, rfl⟩
  · exact ⟨one, [two], by decide, 1, call.1 ei, rfl, fun n => (provides n).1, by rw [hards.1]; rfl⟩
  · exact ⟨one, [], by decide, 1, call.2.1 ei, rfl, fun n => (provides n).2.1, by rw [hards.2.1]; rfl⟩
  · exact ⟨two, [], by decide, 2, call.2.2 ei, rfl, fun n => (provides n).2.2, by rw [hards.2.2]; rfl⟩

/-- The names of the archives have different keys. -/
theorem same_name {k n : Nat} {e f : Name} (he : archives.entry k = some e) (hf : archives.entry n = some f) (h : label e = label f) : k = n ∧ e = f := by
  rcases entries he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases entries hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

/-- Name 2 has one member. -/
theorem picks_last : chosen archives near ⟨near, ⟨2, false⟩, false⟩ = last := by
  obtain ⟨z, g⟩ := ScanLate.chosen_lazy seated (built _ _) (p := near) (i := 1#usize) rfl (d := ⟨near, ⟨2, false⟩, false⟩)
    ⟨last, (lazy_iff _).mpr (.inr (.inr rfl)), (ScanLate.offers_ rfl).mpr ((provides 2).2.2.mpr rfl)⟩
  rcases (lazy_iff _).mp z with e | e | e
  · rw [e] at g; exact absurd ((provides 2).1.mp g) (by decide)
  · rw [e] at g; exact absurd ((provides 2).2.1.mp g) (by decide)
  · exact e

/-- The one reference of a member comes to input 3 before GNU ld reads the library, which has the name too. -/
theorem unhidden {o : Object} (z : Lazy units o) {d : Demand} (ask : d ∈ hard o) : ¬ScanLate.Hid archives [] named place o d := by
  rcases (lazy_iff o).mp z with rfl | rfl | rfl
  · rw [hards.1] at ask
    cases List.mem_singleton.mp ask
    rintro ⟨g, mg, -, ⟨x, hx, -⟩, first_⟩
    rcases List.mem_cons.mp mg with rfl | mg
    · cases hx
    cases List.mem_singleton.mp mg
    rw [picks_last, places.2.1, places.2.2.2.1, places.2.2.2.2] at first_
    simp [LinkResolve.Shadows.readFirst, Place.Lt, LinkResolve.Sooner, Place.group] at first_
  · rw [hards.2.1] at ask; cases ask
  · rw [hards.2.2] at ask; cases ask

theorem inputs {used : Object → Prop} : Inputs (σ := Unit) members none () raise archives [] named [user] units place used where
  seated := seated
  base := built _ _
  distinct := distinct
  just i r h := by
    rcases rows_ h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact ⟨near, rfl⟩
    · exact ⟨far, rfl⟩
    · exact ⟨last, rfl⟩
  defs i o ho k e u he hu := by
    obtain ⟨f, asks, h, n, there, hf, prov, -⟩ := member_row ho
    obtain ⟨v, run, ev⟩ := ProviderPick.key_exact f
    rw [defines i u f asks h there, prov, run]
    constructor
    · intro g
      have : v = u := AppendRows.ok_inj g
      exact (same_name he hf (by rw [← hu, ← ev, this])).1
    · rintro rfl
      cases Option.some.inj (he.symm.trans hf)
      exact congrArg ok (UScalar.eq_of_val_eq (ev.trans hu.symm))
  plain o h := by rcases (lazy_iff o).mp h with rfl | rfl | rfl <;> decide
  rows i o ho := by
    obtain ⟨f, asks, h, n, there, -, -, same⟩ := member_row ho
    refine ⟨_, hard o, there, .all (K := fun d => used o → ¬Served [user] d → _) (fun d ask _ _ => unhidden ((seated.members o).mpr ⟨_, ho⟩) ask), fun listed hl l rows => ?_⟩
    cases AppendRows.ok_inj (show ok none = ok listed from hl)
    exact reads_row f asks h _ same l rows
  writes t i o r listed es _ ho hr hl w := by
    obtain ⟨f, asks, h, n, there, hf, prov, -⟩ := member_row ho
    cases Option.some.inj (AppendRows.ok_inj (there.symm.trans hr))
    cases AppendRows.ok_inj (show ok none = ok listed from hl)
    have es_ := written t f asks h (by rcases entries hf with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]) w
    refine ⟨fun p hp u k e key_ he same => ?_, fun k e u he many hu g => ?_, fun k e u he two_ => ?_⟩
    · rw [es_] at hp
      split at hp
      · cases List.mem_singleton.mp hp
        obtain ⟨v, run, ev⟩ := ProviderPick.key_exact f
        cases AppendRows.ok_inj (run.symm.trans key_)
        exact (prov k).mpr (same_name he hf (same.trans ev)).1
      · cases hp
    · obtain rfl := (prov k).mp g
      cases Option.some.inj (he.symm.trans hf)
      refine ⟨(f, Definition.Real), by rw [es_, ite_eq_left many]; simp, ?_, .inl ((ProviderPick.multi_exact f).trans (congrArg ok many))⟩
      obtain ⟨v, run, ev⟩ := ProviderPick.key_exact f
      rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (ev.trans hu.symm))
    · cases AppendRows.ok_inj ((once_ he).symm.trans two_)
  raises t live flags flags' i o r later at_ ho hr up hf := up live flags flags' i o at_ ho hr hf
end PairWitness
