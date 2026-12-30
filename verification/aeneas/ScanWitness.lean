import ScanStart

/-! A link for which every assumption of `scan_loads` holds. The theorem would say nothing if they excluded each other. A named file
asks for name 1. Behind it in its group is an archive of two members. The first defines name 2, and the second name 1. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_lazy_table bald_resolve_extract_pipeline.bald_resolve_lazy_providers
open LinkResolve (Object Defn Demand Served Offers Provides Shelf Place Lazy demands)
namespace ScanWitness
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open DrainRun DrainStep ScanReplay
open ProviderPick (number several label)

def define (k : Nat) : Defn := ⟨k, 0, 0, 1, 0, 0, none⟩
def object (slot : Nat) (defs : List Defn) (undefined : List LinkResolve.Ref) : Object := ⟨[], defs, [], some slot, [], [], [], undefined, {}⟩

def user : Object := object 0 [] [⟨1, false⟩]
def other : Object := object 1 [define 2] []
def giver : Object := object 2 [define 1] []

def units : List (List Shelf) := [[⟨true, [user]⟩, ⟨false, [other, giver]⟩]]
def place (o : Object) : Place := if o = user then ⟨0, 0, 0⟩ else if o = other then ⟨0, 1, 0⟩ else ⟨0, 1, 1⟩
def spot (i : Nat) : Place := if i = 0 then ⟨0, 0, 0⟩ else if i = 1 then ⟨0, 1, 0⟩ else ⟨0, 1, 1⟩

def vec {T : Type} (l : List T) (h : l.length ≤ Usize.max := by simp only [List.length_cons, List.length_nil]; scalar_tac) : alloc.vec.Vec T := alloc.vec.Vec.from l h
def mem (n : Std.U32) (h : n.val ≠ 0 := by decide) : MemberIndex := ⟨⟨n, by scalar_tac⟩⟩
def nameRef (n : Std.Usize) (h : n.val ≠ 0 := by scalar_tac) : EntryRef := ⟨⟨⟨n, by scalar_tac⟩⟩, ()⟩

def pair (b : Std.U8) : bald_resolve_lazy_buffers.StatePair := ⟨(b,id),(0#u8,id)⟩

def order : bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder :=
  ⟨vec [4#u32, 4#u32, 4#u32], none, vec [], vec [0#u32, 1#u32, 1#u32], false, false, false, false⟩

/-- The table with the strongest definition of each name. Name 1 has entry 1, and name 2 has entry 2. -/
def table (one two : Std.U8) : LazyTable where
  default_guards := ⟨[]⟩
  default_plain := ⟨[]⟩
  plain_versions := ⟨[]⟩
  queries := none
  slots := ⟨vec [pair one, pair two], vec [some ⟨mem 3#u32, some (mem 3#u32)⟩, some ⟨mem 2#u32, some (mem 2#u32)⟩]⟩
  shards := vec []
  key_ranges := none
  shard_mask := 0#usize
  bloom := vec []
  providers := ⟨[]⟩
  later_definers := none
  order := order

def archives : Archives where
  base := table 0#u8 0#u8
  file i := if i = 0 then some user else if i = 1 then some other else if i = 2 then some giver else none
  member i := if i = 1 then some other else if i = 2 then some giver else none
  entry k := if k = 1 then some (nameRef 4#usize) else if k = 2 then some (nameRef 8#usize) else none

theorem lazy_iff (o : Object) : Lazy units o ↔ o = other ∨ o = giver := by
  simp [Lazy, units]

theorem command (xs : List Object) (all : ∀ y ∈ xs, Lazy units y) : Command archives [] units [user] xs place where
  distinct := by decide
  named o := by simp [units]
  placed k u j b r o hu hb hr := by
    rcases k with - | k
    · simp [units] at hu
      subst hu
      rcases j with - | - | j
      · simp at hb; subst hb
        rcases r with - | r
        · simp at hr; subst hr; rfl
        · simp at hr
      · simp at hb; subst hb
        rcases r with - | - | r
        · simp at hr; subst hr; rfl
        · simp at hr; subst hr; rfl
        · simp at hr
      · simp at hb
    · simp [units] at hu
  files o ho _ := by
    rcases List.mem_append.mp ho with h | h
    · simp at h; subst h; exact ⟨0#usize, rfl⟩
    · rcases (lazy_iff o).mp (all o h) with rfl | rfl
      · exact ⟨1#usize, rfl⟩
      · exact ⟨2#usize, rfl⟩
  plain o ho := by
    have : o = user ∨ o = other ∨ o = giver := by
      rcases ho with h | h | h
      · simp at h; exact .inl h
      · exact .inr ((lazy_iff o).mp h)
      · exact .inr ((lazy_iff o).mp (all o h))
    rcases this with rfl | rfl | rfl <;> decide
  quiet p hp := by cases hp
  early p hp d hd _ served := by
    obtain ⟨o, ho, x, hx, -⟩ := served
    simp at ho; subst ho; cases hx

theorem gives (k i : Nat) : Gives archives k i ↔ (k = 2 ∧ i = 1) ∨ (k = 1 ∧ i = 2) := by
  constructor
  · rintro ⟨p, hp, x, hx, rfl⟩
    simp only [archives] at hp
    split at hp
    · cases hp; simp [other, object, define] at hx; subst hx; exact .inl ⟨rfl, by assumption⟩
    · split at hp
      · cases hp; simp [giver, object, define] at hx; subst hx; exact .inr ⟨rfl, by assumption⟩
      · cases hp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨other, rfl, define 2, by decide, rfl⟩
    · exact ⟨giver, rfl, define 1, by decide, rfl⟩

theorem entries {k : Nat} {e : Name} (h : archives.entry k = some e) : (k = 1 ∧ e = nameRef 4#usize) ∨ (k = 2 ∧ e = nameRef 8#usize) := by
  simp only [archives] at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · split at h
    · cases h; exact .inr ⟨by assumption, rfl⟩
    · cases h

theorem files {i : Nat} {p : Object} (h : archives.file i = some p) : (i = 0 ∧ p = user) ∨ (i = 1 ∧ p = other) ∨ (i = 2 ∧ p = giver) := by
  simp only [archives] at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · split at h
    · cases h; exact .inr (.inl ⟨by assumption, rfl⟩)
    · split at h
      · cases h; exact .inr (.inr ⟨by assumption, rfl⟩)
      · cases h

theorem members_ {i : Nat} {p : Object} (h : archives.member i = some p) : (i = 1 ∧ p = other) ∨ (i = 2 ∧ p = giver) := by
  simp only [archives] at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · split at h
    · cases h; exact .inr ⟨by assumption, rfl⟩
    · cases h

private theorem ranks : ScanReach.rankOf (ProviderPick.scan order) 0 = 4 ∧ ScanReach.rankOf (ProviderPick.scan order) 1 = 4 ∧
    ScanReach.rankOf (ProviderPick.scan order) 2 = 4 := by
  simp [ScanReach.rankOf, ProviderPick.scan, order, vec]
private theorem first : ScanReach.startOf (ProviderPick.scan order) 0 = 0 ∧ ScanReach.startOf (ProviderPick.scan order) 1 = 1 ∧
    ScanReach.startOf (ProviderPick.scan order) 2 = 1 := by
  simp [ScanReach.startOf, ProviderPick.scan, order, vec]
private theorem places : place user = ⟨0, 0, 0⟩ ∧ place other = ⟨0, 1, 0⟩ ∧ place giver = ⟨0, 1, 1⟩ := ⟨rfl, rfl, rfl⟩

theorem seated : Seated archives units place where
  members o := by
    rw [lazy_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, h⟩
      rcases members_ h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  unit i j p q hi hj := by
    show ScanReach.rankOf (ProviderPick.scan order) i < ScanReach.rankOf (ProviderPick.scan order) j ↔ _
    rcases files hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases files hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ranks, places]
  shelf i j p q hi hj _ := by
    show ScanReach.startOf (ProviderPick.scan order) i = ScanReach.startOf (ProviderPick.scan order) j ↔ _
    rcases files hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases files hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [first, places]
  index i j p q hi hj := by
    rcases files hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases files hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Place.Lt, places]
  within i j p q hi hj _ := by
    rcases files hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases files hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [places]

private theorem length_ : order.rank.val.length = 3 ∧ order.start.val.length = 3 := by simp [order, vec]

private theorem alone_ {T : Type} (inst : core.ops.function.Fn T Provider (Option MemberIndex)) (f : T) (one two : Std.U8) (e : EntryRef) (r : Std.Usize) :
    LazyTable.pick_among inst (table one two) e r f = ok none := by
  obtain ⟨k, first, -⟩ := ProviderPick.key_exact e
  unfold LazyTable.pick_among
  refine (Straight.pass first _).trans ((Straight.pass (ProviderPick.lookup_exact _ k) _).trans ?_)
  exact (Straight.pass (x := core.ops.control_flow.ControlFlow.Break none) rfl _).trans rfl

/-- The states of the names do not change what a reference picks. -/
theorem same_pick (one two : Std.U8) (e : Name) (i : Std.Usize) : (table one two).pick e i = (table 0#u8 0#u8).pick e i := by
  unfold LazyTable.pick
  refine (Straight.pass (ProviderPick.multi_exact _) _).trans ((Straight.pass (ProviderPick.multi_exact _) _).trans ?_).symm
  by_cases h : several { e with marker := () } = true
  · rw [ite_eq_left h, ite_eq_left h]
    refine (Straight.pass (alone_ _ _ _ _ _ _) _).trans (Eq.trans ?_ (Straight.pass (alone_ _ _ _ _ _ _) _).symm)
    have later (one two : Std.U8) : core.option.Option.or_else LazyTable.pick.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionMemberIndex none
        (table one two, { e with marker := () }, i) = ok none := alone_ _ _ _ _ _ _
    refine (Straight.pass (later 0#u8 0#u8) _).trans ?_
    refine Eq.trans ?_ (Straight.pass (later one two) _).symm
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

theorem built (one two : Std.U8) : Built archives (table one two) where
  plain := rfl
  versions := rfl
  ready := ⟨rfl, rfl, length_.2.trans length_.1.symm⟩
  within i o h := by
    show i < order.rank.val.length
    rw [length_.1]
    rcases files h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  sub i o h := by rcases members_ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  missing k none_ i g := by
    rcases (gives k i).mp g with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases none_
  listed k e h := by
    rcases entries h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, ⟨mem 3#u32, some (mem 3#u32)⟩, by simp [ProviderPick.stored, table, vec, label, nameRef], ?_⟩
      rw [ite_eq_right (by decide)]
      refine ⟨⟨(gives _ _).mpr (.inr ⟨rfl, rfl⟩), fun j lt _ g => ?_⟩, fun i h => ?_⟩
      · rcases (gives _ _).mp g with ⟨c, -⟩ | ⟨-, rfl⟩
        · cases c
        · exact absurd lt (by decide)
      · rcases (gives _ _).mp h.1 with ⟨c, -⟩ | ⟨-, rfl⟩
        · cases c
        · rfl
    · refine ⟨by decide, ⟨mem 2#u32, some (mem 2#u32)⟩, by simp [ProviderPick.stored, table, vec, label, nameRef], ?_⟩
      rw [ite_eq_right (by decide)]
      refine ⟨⟨(gives _ _).mpr (.inl ⟨rfl, rfl⟩), fun j lt _ g => ?_⟩, fun i h => ?_⟩
      · rcases (gives _ _).mp g with ⟨-, rfl⟩ | ⟨c, -⟩
        · exact absurd lt (by decide)
        · cases c
      · rcases (gives _ _).mp h.1 with ⟨-, rfl⟩ | ⟨c, -⟩
        · rfl
        · cases c
  least k e m he hm i g := by
    rcases entries he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hm <;> rcases (gives _ _).mp g with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> first | exact Nat.le_refl _ | cases h
  twins k e _ _ i j gi gj _ := by
    rcases (gives _ _).mp gi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases (gives _ _).mp gj with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> first | rfl | cases h
  order := rfl
  shared k e he := by
    refine iff_of_true (fun r s h => ?_) fun r s h => ?_ <;> rcases entries he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [archives, table, vec, nameRef, pair] at h <;> omega
  steady _ e i _ _ _ := same_pick one two e i

theorem distinct : Distinct archives := by
  intro k n e f he hf same
  rcases entries he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases entries hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd same (by decide)

def flags (one two : Bool) : Slice Bool := Slice.from [true, one, two] (by simp only [List.length_cons, List.length_nil]; scalar_tac)

/-- The table and the flags at the start: only the named file is loaded. -/
theorem starts_at : At archives (table 0#u8 0#u8) [user] (flags false false) where
  toBuilt := built _ _
  bytes k q h := by
    rcases entries h with ⟨rfl, e⟩ | ⟨rfl, e⟩
    all_goals
      unfold SeedNeeds.Records SeedNeeds.bytes
      rw [show SeedNeeds.label q = label q.entry from rfl, e]
      refine ⟨by decide, _, 0, ?_, Nat.max_eq_left (Nat.zero_le _)⟩
      simp [table, vec, label, nameRef, pair, SeedNeeds.strongest, user, object]
  inside i o h := by rcases members_ h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [flags]
  flag i o h := by rcases members_ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [flags, user, other, giver, object]

private theorem spots : spot 0 = ⟨0, 0, 0⟩ ∧ spot 1 = ⟨0, 1, 0⟩ ∧ spot 2 = ⟨0, 1, 1⟩ := ⟨rfl, rfl, rfl⟩
theorem ranks_ : ScanVisits.rankOf order 0 = 4 ∧ ScanVisits.rankOf order 1 = 4 ∧ ScanVisits.rankOf order 2 = 4 := ranks
theorem first_ : ScanVisits.startOf order 0 = 0 ∧ ScanVisits.startOf order 1 = 1 ∧ ScanVisits.startOf order 2 = 1 := first
private theorem three {i : Nat} (h : i < order.rank.val.length) : i = 0 ∨ i = 1 ∨ i = 2 := by rw [length_.1] at h; omega

theorem seat : Placing archives [] [user] units place spot where
  placed := by
    refine ⟨length_.2.trans length_.1.symm, fun i h => ?_, fun i j hi hj => ?_, fun i j hi hj _ => ?_, fun i j hi hj _ s => ?_⟩
    · have size : (wide archives [] [user] units place).size 0 = 2 := by simp [LinkResolve.Table.size, wide, units]
      rcases three h with rfl | rfl | rfl <;> simp only [spots] <;> rw [size] <;> decide
    · change ScanVisits.rankOf order i < ScanVisits.rankOf order j ↔ _
      rcases three hi with rfl | rfl | rfl <;> rcases three hj with rfl | rfl | rfl <;> simp [ranks_, spots]
    · change ScanVisits.startOf order i < ScanVisits.startOf order j ↔ _
      rcases three hi with rfl | rfl | rfl <;> rcases three hj with rfl | rfl | rfl <;> simp [first_, spots]
    · change ScanVisits.startOf order i = ScanVisits.startOf order j at s
      rcases three hi with rfl | rfl | rfl <;> rcases three hj with rfl | rfl | rfl <;> simp [first_, spots] at s ⊢
  file i o h := by rcases files h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  small := by show order.rank.val.length < _; rw [length_.1]; decide
  rowed i j n h1 h2 hj same := by
    change ScanReach.startOf (ProviderPick.scan order) i = ScanReach.startOf (ProviderPick.scan order) j at same
    show ScanReach.startOf (ProviderPick.scan order) n = ScanReach.startOf (ProviderPick.scan order) i
    have hj' : j < order.rank.val.length := hj
    rcases three hj' with rfl | rfl | rfl <;> rcases three (show i < _ by omega) with rfl | rfl | rfl <;>
      rcases three (show n < _ by omega) with rfl | rfl | rfl <;> simp [first] at same ⊢ <;> omega
  apart o h m := by
    simp only [List.mem_singleton] at m
    subst m
    rcases (lazy_iff _).mp h with e | e <;> exact absurd e (by decide)

/-! What the members have in their rows: each defines one name, and asks for none. -/

abbrev Row := ServeStep.Member
def spelt : Slice Std.U8 := Slice.from [] (by scalar_tac)
def row (n : Std.Usize) (h : n.val ≠ 0 := by scalar_tac) : Row :=
  (Slice.from [.StrongDef spelt] (by simp only [List.length_cons, List.length_nil]; scalar_tac), Slice.from [] (by scalar_tac),
    Slice.from [some (nameRef n h)] (by simp only [List.length_cons, List.length_nil]; scalar_tac))
def rowOf (i : Std.Usize) : Option Row := if i.val = 1 then some (row 8#usize) else if i.val = 2 then some (row 4#usize) else none
def members : core.ops.function.Fn Unit Std.Usize (Option Row) :=
  ⟨⟨⟨fun _ i => ok (rowOf i)⟩, fun f i => ok (rowOf i, f)⟩, fun _ i => ok (rowOf i)⟩

/-- The table after a member is loaded has the strongest definitions of the loaded files. -/
def raise (t : LazyTable) (r : Row) (later : LazyTable) : Prop := ∀ live (flags flags' : Slice Bool) (i : Std.Usize) (o : Object), At archives t live flags →
  archives.member i.val = some o → members.call () i = ok (some r) → flags'.val = flags.val.set i.val true → At archives later (live ++ [o]) flags'

theorem rows_ {i : Std.Usize} {r : Row} (h : members.call () i = ok (some r)) : (i.val = 1 ∧ r = row 8#usize) ∨ (i.val = 2 ∧ r = row 4#usize) := by
  have h : rowOf i = some r := AppendRows.ok_inj h
  unfold rowOf at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · split at h
    · cases h; exact .inr ⟨by assumption, rfl⟩
    · cases h

theorem provides (k : Nat) : (Provides k other ↔ k = 2) ∧ (Provides k giver ↔ k = 1) := by
  constructor
  · constructor
    · rintro ⟨x, hx, rfl⟩; simp [other, object, define] at hx; rw [hx]
    · rintro rfl; exact ⟨define 2, by decide, rfl⟩
  · constructor
    · rintro ⟨x, hx, rfl⟩; simp [giver, object, define] at hx; rw [hx]
    · rintro rfl; exact ⟨define 1, by decide, rfl⟩

/-- Foreign functions that find nothing. A group skips no visit. -/
instance : Foreign Unit := by constructor <;> intros <;> exact Unit
@[instance_reducible] instance : Calls Unit := by
  constructor <;> intros <;> first
    | exact ok none | exact ok () | exact ok (.Ok ()) | exact ok (true, ()) | exact ok false | exact ok ⟨0#u32⟩ | exact ok 0#usize | exact fail .undef

theorem never_twice (n : Std.Usize) (z : n.val ≠ 0) (h : n.val &&& 2 = 0) : (nameRef n z).dup = ok false := by
  have : (n &&& 2#usize) = 0#usize := (UScalar.eq_equiv _ _).mpr (by rw [UScalar.val_and]; exact h)
  unfold EntryRef.dup bald_resolve_lazy_buffers.NameOrdinal.dup nameRef
  simp only [core.num.nonzero.NonZero.get, bind_ok, lift]
  show ok (n &&& 2#usize != 0#usize) = _
  rw [this]
  rfl

theorem single (n : Std.Usize) (h : n = 4#usize ∨ n = 8#usize) (z : n.val ≠ 0) :
    several (nameRef n z) = false ∧ (nameRef n z).multi = ok false ∧ (nameRef n z).dup = ok false ∧ (nameRef n z).key = ok (if n = 4#usize then 1#usize else 2#usize) := by
  have s : several (nameRef n z) = false := by rcases h with rfl | rfl <;> decide +revert
  obtain ⟨k, run, ek⟩ := ProviderPick.key_exact (nameRef n z)
  refine ⟨s, (ProviderPick.multi_exact _).trans (by rw [s]), never_twice n z (by rcases h with rfl | rfl <;> decide), ?_⟩
  rw [run]
  refine congrArg ok ((UScalar.eq_equiv _ _).mpr (ek.trans ?_))
  clear run ek
  rcases h with rfl | rfl <;> decide +revert

/-- No name of these is in several archives or twice in one. -/
theorem plain_entry {k : Nat} {e : Name} (h : archives.entry k = some e) : several e = false ∧ e.dup = ok false := by
  rcases entries h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨(single _ (.inl rfl) _).1, (single _ (.inl rfl) _).2.2.1⟩
  · exact ⟨(single _ (.inr rfl) _).1, (single _ (.inr rfl) _).2.2.1⟩

private theorem reads_row (n : Std.Usize) (z : n.val ≠ 0) (l : List Std.Usize) (h : l.map (·.val) = ScanAppend.rowsOf (row n z) none) :
    AppendRows.Reads archives (row n z).1 (row n z).2.1 (row n z).2.2 l [] := by
  have : ScanAppend.rowsOf (row n z) none = [0] := by simp [ScanAppend.rowsOf, row]
  rw [this] at h
  rcases l with - | ⟨r, - | ⟨r', l⟩⟩
  · simp at h
  · have : r = 0#usize := UScalar.eq_of_val_eq (by simpa using h)
    subst this
    exact .skip (x := .StrongDef spelt) (o := some (nameRef n z)) (by simp [Slice.index_usize, row]) trivial (by simp [Slice.index_usize, row]) .nil
  · simp at h

theorem inputs {used : Object → Prop} : Inputs (σ := Unit) members none () raise archives [] [user] [user] units place used where
  seated := seated
  base := built _ _
  distinct := distinct
  just i r h := by
    rcases rows_ h with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact ⟨other, rfl⟩
    · exact ⟨giver, rfl⟩
  defs i o ho k e u he hu := by
    constructor
    · rintro ⟨r, hr, n, x, e', h1, -, h3, h4⟩
      have key_ : ∀ (m : Std.Usize) (z : m.val ≠ 0), r = row m z → e' = nameRef m z := by
        rintro m z rfl
        rcases n with - | n
        · simpa [row] using h3.symm
        · simp [row] at h3
      rcases rows_ hr with ⟨ei, er⟩ | ⟨ei, er⟩ <;> rw [ei] at ho <;> cases key_ _ _ er
      · cases ho
        have hk := AppendRows.ok_inj ((single 8#usize (.inr rfl) _).2.2.2.symm.trans h4)
        rcases entries he with ⟨-, rfl⟩ | ⟨rfl, -⟩
        · rw [← hk] at hu; exact absurd hu (by decide)
        · exact (provides _).1.mpr rfl
      · cases ho
        have hk := AppendRows.ok_inj ((single 4#usize (.inl rfl) _).2.2.2.symm.trans h4)
        rcases entries he with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact (provides _).2.mpr rfl
        · rw [← hk] at hu; exact absurd hu (by decide)
    · intro g
      have make : ∀ (m : Std.Usize) (z : m.val ≠ 0), members.call () i = ok (some (row m z)) → (nameRef m z).key = ok u → SegmentClaims.Defines members () i u :=
        fun m z hr hk => ⟨_, hr, 0, .StrongDef spelt, nameRef m z, by simp [row], trivial, by simp [row], hk⟩
      rcases members_ ho with ⟨ei, rfl⟩ | ⟨ei, rfl⟩
      · obtain rfl := (provides _).1.mp g
        cases he
        refine make 8#usize (by scalar_tac) (by show ok (rowOf i) = _; rw [rowOf, ite_eq_left ei]) ?_
        rw [(single 8#usize (.inr rfl) _).2.2.2]
        exact congrArg ok ((UScalar.eq_equiv _ _).mpr hu.symm)
      · obtain rfl := (provides _).2.mp g
        cases he
        refine make 4#usize (by scalar_tac) (by show ok (rowOf i) = _; rw [rowOf, ite_eq_right (by omega), ite_eq_left ei]) ?_
        rw [(single 4#usize (.inl rfl) _).2.2.2]
        exact congrArg ok ((UScalar.eq_equiv _ _).mpr hu.symm)
  plain o h := by rcases (lazy_iff o).mp h with rfl | rfl <;> decide
  rows i o ho := by
    rcases members_ ho with ⟨ei, rfl⟩ | ⟨ei, rfl⟩
    · refine ⟨row 8#usize, [], by show ok (rowOf i) = _; rw [rowOf, ite_eq_left ei], by rw [show hard other = [] by decide +kernel]; exact .nil, fun listed h l hl => ?_⟩
      cases AppendRows.ok_inj (show ok none = ok listed from h)
      exact reads_row _ _ l hl
    · refine ⟨row 4#usize, [], by show ok (rowOf i) = _; rw [rowOf, ite_eq_right (by omega), ite_eq_left ei], by rw [show hard giver = [] by decide +kernel]; exact .nil, fun listed h l hl => ?_⟩
      cases AppendRows.ok_inj (show ok none = ok listed from h)
      exact reads_row _ _ l hl
  writes t i o r listed es _ ho hr hl w := by
    refine ⟨?_, fun k e u he many => ?_, fun k e u he two => ?_⟩
    · cases AppendRows.ok_inj (show ok none = ok listed from hl)
      have nothing : ∀ (m : Std.Usize) (z : m.val ≠ 0), m = 4#usize ∨ m = 8#usize → r = row m z → es = [] := by
        rintro m z hm rfl
        obtain ⟨ls, all, rfl⟩ := w
        have zip : (row m z).1.val.zip (row m z).2.2.val = [(.StrongDef spelt, some (nameRef m z))] := by simp [row]
        rw [zip] at all
        cases all with
        | cons h rest =>
          cases rest
          have : ScanRecord.rowNames t (.StrongDef spelt, some (nameRef m z)) = ok [] := by
            have own : ScanRecord.wants (nameRef m z) Definition.Real = ok [] := by
              unfold ScanRecord.wants
              refine (Straight.pass (single m hm z).2.1 _).trans ?_
              exact (Straight.pass (single m hm z).2.2.1 _).trans rfl
            unfold ScanRecord.rowNames
            refine (Straight.pass (x := some Definition.Real) rfl _).trans ?_
            refine (Straight.pass own _).trans ?_
            exact (Straight.pass (x := none) rfl _).trans rfl
          cases AppendRows.ok_inj (this.symm.trans h)
          rfl
      have : es = [] := by
        rcases rows_ hr with ⟨-, er⟩ | ⟨-, er⟩
        · exact nothing _ _ (.inr rfl) er
        · exact nothing _ _ (.inl rfl) er
      subst this
      intro p hp; cases hp
    · rw [(plain_entry he).1] at many; cases many
    · cases AppendRows.ok_inj ((plain_entry he).2.symm.trans two)
  raises t live flags flags' i o r later at_ ho hr up hf := up live flags flags' i o at_ ho hr hf

/-! The start of the scan. -/

abbrev Visit := bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit
abbrev Waiting := bald_resolve_extract_waiting.scan.Waiting
abbrev Chosen := bald_resolve_extract_chosen.Chosen (σ := Unit)
abbrev Scan := bald_resolve_extract_drain.Scan (σ := Unit)

/-- The reference of the named file to name 1. The second member has it. -/
def ask : SeedNeeds.Entry where
  entry := nameRef 4#usize
  member := some (mem 3#u32)
  fallback := mem 3#u32
  upgrade_common := false
  after_provider := false
  in_group := false
  «local» := false
  early := false
  blocked := false
  expression := false
  late_expression := false

def chosen : Chosen where
  shared_commons := ()
  reasons := none
  causal_only := true
  triggers := none
  read_at := 0#usize
  library_passes := vec []
  drawing := vec []
  followed := vec []
  released_late := false
  missed_late := false
  released_needed := false
  load_at := vec []
  restart_on_conflict := false
  map_walk := ⟨none, none, (), (), 0#usize, (), some ⟨[]⟩, none⟩
  group_passes := .Inactive
  weak_definers := ⟨[]⟩
  weak_pairs := vec []
  weak_order := ⟨[]⟩
  providers := ⟨[]⟩
  contested := (false, id)
  order := .Scan (vec [⟨4#u32, 0#u32, 0#u32⟩, ⟨4#u32, 0#u32, 1#u32⟩, ⟨4#u32, 0#u32, 1#u32⟩])
  lld_frontiers := none
  lld_omit_member_causes := false
  lld_picks := ⟨[]⟩
  lld_conflict := (false, id)
  last_lld_load := none
  lld_shadowed := ⟨[]⟩
  walked := ⟨[]⟩
  drains := 0#u32
  seeds := 0#usize
  redefined := vec []
  unproved := ⟨vec []⟩
  sweeps := ⟨[]⟩
  group_shadows := ⟨[]⟩
  visit := ⟨0#u32, 0#u32, 0#u32⟩
  strong_definers := ⟨[]⟩

theorem asked : bald_resolve_extract_queue.QueueEntry.reference_from (table 0#u8 0#u8) (nameRef 4#usize) 0#usize = ok ask := by
  have picks : (table 0#u8 0#u8).pick (nameRef 4#usize) 0#usize = ok (mem 3#u32) := by
    obtain ⟨m, run, first⟩ : ∃ m, (table 0#u8 0#u8).pick (nameRef 4#usize) 0#usize = ok m ∧ m = mem 3#u32 := by
      unfold LazyTable.pick
      refine ⟨mem 3#u32, (Straight.pass (single 4#usize (.inl rfl) (by decide)).2.1 _).trans ?_, rfl⟩
      obtain ⟨i, h1, h2⟩ := ProviderPick.stored_exact (t := table 0#u8 0#u8) (e := nameRef 4#usize) (m := ⟨mem 3#u32, some (mem 3#u32)⟩)
        (by simp [ProviderPick.stored, table, vec, label, nameRef]) (by decide)
      exact (Straight.pass h1 _).trans ((Straight.pass h2 _).trans rfl)
    rw [run, first]
  obtain ⟨i, index, ei⟩ := ProviderPick.index_exact (mem 3#u32)
  have ei : i.val = 2 := ei
  unfold bald_resolve_extract_queue.QueueEntry.reference_from
  refine (Straight.pass picks _).trans ((Straight.pass index _).trans ?_)
  have no : ¬ (0#usize > i) := by show ¬ i.val < 0; omega
  simp only [no, ite_false, decide_false]
  refine (Straight.pass (x := false) rfl _).trans ?_
  refine (Straight.pass (x := order) rfl _).trans ?_
  refine (Straight.pass (x := false) rfl _).trans ?_
  exact (Straight.pass (x := ask) rfl _).trans rfl

theorem no_turns : ∃ w : Waiting, ScanQueue.Good w ∧ ScanQueue.waits w = [] ∧ w.buckets.val.length = 0 := by
  obtain ⟨t, -, fine, none_⟩ := ScanTies.default_exact
  refine ⟨⟨0#u128, t, ⟨[], false⟩, vec [], none⟩, ⟨fine, by exact .nil, by simp, by simp, by exact .nil, by simp, by simp⟩, ?_, by simp [vec]⟩
  simp [ScanQueue.waits, none_, ScanQueue.rows]

def causes : AppendRows.Causes := vec [(spelt, .File (0#u32))]
def first_visit : Visit := ⟨4#u32, 0#u32, 1#u32⟩
def seen : bald_resolve_lazy_buffers.seen.DefinitionSet := .Sparse ⟨[]⟩
def scan (w : Waiting) : Scan := ⟨w, (), none, ⟨0#u32, 0#u32, 0#u32⟩, seen⟩

theorem unroll_loop {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (body x >>= fun r => match r with | ControlFlow.cont y => loop body y | ControlFlow.done z => ok z) := by
  rw [loop.eq_def]
  refine congrArg (body x >>= ·) (funext fun r => ?_)
  cases r <;> rfl

/-- The turn of the reference: the first visit of the archive after the named file. -/
theorem first_turn {w : Waiting} (good : ScanQueue.Good w) (none_ : ScanQueue.waits w = []) (small : w.buckets.val.length = 0) :
    ∃ u, bald_resolve_extract_drain.wait_for_first_visits (table 0#u8 0#u8) chosen (vec [ask]).deref causes.deref (flags false false) (scan w) 0#usize = ok (scan u) ∧
      ScanQueue.Good u ∧ (ScanQueue.waits u).Perm [(ScanQueue.code first_visit 0, 2 * 2 ^ 32 + 0)] := by
  obtain ⟨target, index, et⟩ := ProviderPick.index_exact (mem 3#u32)
  have et : target.val = 2 := et
  have positive : 0 < Usize.max := by scalar_tac
  obtain ⟨u, push, good', perm, -⟩ := ScanQueue.push_exact w good first_visit 0#u32 target 0#usize (by rw [et]; decide) (by decide)
    (by rw [none_]; exact positive) (.inl (by rw [small]; exact positive))
  refine ⟨u, ?_, good', by rw [none_, et] at perm; exact perm⟩
  have target_ : ask.target = ok target := by
    unfold bald_resolve_extract_queue.QueueEntry.target
    simpa [lift, ask, core.option.Option.unwrap_or] using index
  have one : (vec [ask]).deref.val = [ask] := by simp [vec, alloc.vec.Vec.deref]
  obtain ⟨s, cut, es⟩ : ∃ s : Slice SeedNeeds.Entry, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice SeedNeeds.Entry)
      (vec [ask]).deref { start := 0#usize } = ok s ∧ s.val = [ask] := by
    simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index, one]
  have next0 : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter SeedNeeds.Entry)
      ⟨⟨s, 0⟩, 0#usize⟩ = ok (some (0#usize, ask), ⟨⟨s, 1⟩, 1#usize⟩) := by
    have e : core.slice.iter.IteratorSliceIter.next (⟨s, 0⟩ : core.slice.iter.Iter SeedNeeds.Entry) = ok (some ask, ⟨s, 1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      have lt : 0 < s.val.length := by rw [es]; decide
      rw [dite_eq_left (show 0 < s.len.val from lt)]
      have get : s.val[0] = ask := by simp [es]
      exact congrArg (fun x => ok (some x, _)) get
    obtain ⟨n, add, -, en⟩ := Straight.plusSize 0#usize 1#usize (by show 0 + 1 ≤ _; omega)
    have en : n = 1#usize := UScalar.eq_of_val_eq en
    subst en
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
    refine (Straight.pass e _).trans ?_
    exact (Straight.pass add _).trans rfl
  have next1 : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter SeedNeeds.Entry)
      ⟨⟨s, 1⟩, 1#usize⟩ = ok (none, ⟨⟨s, 1⟩, 1#usize⟩) := by
    have e : core.slice.iter.IteratorSliceIter.next (⟨s, 1⟩ : core.slice.iter.Iter SeedNeeds.Entry) = ok (none, ⟨s, 1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_right (by show ¬ 1 < s.val.length; rw [es]; decide)]
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
    exact (Straight.pass e _).trans rfl
  have visit_ : (table 0#u8 0#u8).order.next_visit target ⟨4#u32, 0#u32, 0#u32⟩ = ok first_visit := by
    have r : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) order.rank target = ok 4#u32 := by
      rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, order, vec, et]
    have a : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) order.start target = ok 1#u32 := by
      rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, order, vec, et]
    unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.next_visit
    refine (Straight.pass r _).trans ((Straight.pass a _).trans ?_)
    refine (Straight.pass (x := Ordering.eq) (by rfl) _).trans ?_
    refine (Straight.pass (x := 0#u32) (by rfl) _).trans ?_
    obtain ⟨z, p1, p2, ez⟩ := Straight.plus32 0#u32 0#u32 (by decide)
    have ez : z = 0#u32 := UScalar.eq_of_val_eq ez
    subst ez
    exact (Straight.pass (x := 0#u32) (by first | exact p1 | exact congrArg ok p2) _).trans rfl
  have waits_ : bald_resolve_extract_drain.wait (σ := Unit) w () (flags false false) (first_visit, 0#u32) target 0#usize = ok (u, ()) := by
    unfold bald_resolve_extract_drain.wait
    refine (Straight.pass (x := false) ?_ _).trans ?_
    · simp [Slice.index_usize, flags, et]
    · exact (Straight.pass push _).trans rfl
  unfold bald_resolve_extract_drain.wait_for_first_visits
  refine (Straight.pass cut _).trans ?_
  refine (Straight.pass (x := (⟨s, 0⟩ : core.slice.iter.Iter SeedNeeds.Entry)) rfl _).trans ?_
  refine (Straight.pass (x := (⟨⟨s, 0⟩, 0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter SeedNeeds.Entry))) rfl _).trans ?_
  unfold bald_resolve_extract_drain.wait_for_first_visits_loop
  rw [unroll_loop]
  refine (Straight.pass (x := ControlFlow.cont ((⟨⟨s, 1⟩, 1#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter SeedNeeds.Entry)), scan u)) ?_ _).trans ?_
  · unfold bald_resolve_extract_drain.wait_for_first_visits_loop.body
    refine (Straight.pass next0 _).trans ?_
    obtain ⟨z, p1, p2, ez⟩ := Straight.plusSize 0#usize 0#usize (by decide)
    have ez : z = 0#usize := UScalar.eq_of_val_eq ez
    subst ez
    refine (Straight.pass (x := 0#usize) (by first | exact p1 | exact congrArg ok p2) _).trans ?_
    have cause : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice ((Slice Std.U8) × bald_resolve_extract_types.WhyReferrer))
        causes.deref 0#usize = ok (some (spelt, .File 0#u32)) := by
      simp [causes, vec, alloc.vec.Vec.deref, core.slice.Slice.get]
    refine (Straight.pass cause _).trans ?_
    refine (Straight.pass (x := none) ?_ _).trans ?_
    · show bald_resolve_map_walk.MapWalk.script_source chosen.map_walk _ _ = _
      exact (Straight.pass (x := none) rfl _).trans rfl
    refine (Straight.pass (x := ⟨4#u32, 0#u32, 0#u32⟩) ?_ _).trans ?_
    · unfold core.option.Option.unwrap_or_else
      dsimp only
      unfold bald_resolve_extract_drain.wait_for_first_visits.closure_1.Insts.CoreOpsFunctionFnOnceTupleVisit.call_once
      refine (Straight.pass cause _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      refine (Straight.pass (x := 0#usize) rfl _).trans ?_
      simp [Slice.index_usize, vec, alloc.vec.Vec.deref]
    refine (Straight.pass (x := target) target_ _).trans ?_
    refine (Straight.pass (x := order) rfl _).trans ?_
    refine (Straight.pass visit_ _).trans ?_
    exact (Straight.pass waits_ _).trans rfl
  · show loop _ _ = _
    rw [unroll_loop]
    refine (Straight.pass (x := ControlFlow.done (scan u)) ?_ _).trans rfl
    unfold bald_resolve_extract_drain.wait_for_first_visits_loop.body
    exact (Straight.pass next1 _).trans rfl

/-! The round that loads the second member. -/

/-- The spot of the reference in the queue of turns. -/
def turn : ScanTurn.Spot := ⟨0, 2, first_visit, 0#u32⟩

theorem held {u : Waiting} (good : ScanQueue.Good u) (perm : (ScanQueue.waits u).Perm [(ScanQueue.code first_visit 0, 2 * 2 ^ 32 + 0)]) :
    ScanTurn.Held order u [turn] :=
  ⟨good, perm, fun x hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    refine ⟨by decide, by decide, by rw [length_.1]; decide, ?_, ?_⟩
    · exact ranks_.2.2.symm
    · exact first_.2.2.symm⟩

theorem pops {u : Waiting} (h : ScanTurn.Held order u [turn]) : ∃ w, u.pop = ok (some (first_visit, 0#u32, 0#usize), w) ∧ ScanTurn.Held order w [] := by
  obtain ⟨-, go⟩ := ScanTurn.turn_exact seat.placed h
  obtain ⟨x, rest, i, w, run, at_, split_, held, -⟩ := go (by simp)
  have one := split_.length_eq
  cases rest with
  | cons y ys => simp at one
  | nil =>
    have : x = turn := by simpa using (split_.mem_iff.mpr List.mem_cons_self)
    subst this
    have : i = 0#usize := UScalar.eq_of_val_eq (by simpa [turn] using at_)
    subst this
    exact ⟨w, run, held⟩

def turned : Chosen := { chosen with visit := first_visit }
def visited (w : Waiting) : Scan := ⟨w, (), none, first_visit, seen⟩

/-- `has_turn` lets the reference go on to its member. -/
theorem takes_turn (w : Waiting) (q : Slice SeedNeeds.Entry) (eq : q.val = [ask]) (defs : Slice bald_resolve_extract_queue.ReadDefinition) (none_ : defs.val = []) :
    bald_resolve_extract_drain.has_turn members (table 0#u8 0#u8) chosen () (q, causes.deref, flags false false) defs (scan w) (first_visit, 0#u32, 0#usize) =
      ok (true, turned, q, visited w) := by
  obtain ⟨target, index, et⟩ := ProviderPick.index_exact (mem 3#u32)
  have et : target.val = 2 := et
  have target_ : ask.target = ok target := by
    unfold bald_resolve_extract_queue.QueueEntry.target
    simpa [lift, ask, core.option.Option.unwrap_or] using index
  obtain ⟨k, packs, -⟩ := ScanQueue.sweep_exact first_visit 0#u32
  have over : bald_resolve_extract_drain.pass_over (table 0#u8 0#u8) chosen (scan w).passed k = ok (chosen, ()) := by
    unfold bald_resolve_extract_drain.pass_over
    refine (Straight.pass (x := (chosen.map_walk, chosen.group_passes, ())) ?_ _).trans rfl
    unfold bald_resolve_extract_drain.pass_over_loop
    rw [unroll_loop]
    refine (Straight.pass (x := ControlFlow.done (chosen.map_walk, chosen.group_passes, ())) ?_ _).trans rfl
    unfold bald_resolve_extract_drain.pass_over_loop.body
    exact (Straight.pass (x := none) rfl _).trans rfl
  have no : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_resolve_extract_queue.ReadDefinition) defs 0#usize = ok none := by
    simp [core.slice.Slice.get, none_]
  have walks : bald_resolve_map_walk.MapWalk.advance members chosen.map_walk (table 0#u8 0#u8) () (first_visit, 0#u32, target) defs = ok chosen.map_walk := by
    unfold bald_resolve_map_walk.MapWalk.advance
    refine (Straight.pass (x := order) rfl _).trans ?_
    refine (Straight.pass (x := false) rfl _).trans ?_
    refine (Straight.pass (x := (chosen.map_walk.commons, true)) ?_ _).trans ?_
    · exact (Straight.pass (x := true) rfl _).trans ((Straight.pass (x := true) rfl _).trans rfl)
    refine (Straight.pass (x := false) rfl _).trans ?_
    refine (Straight.pass (x := ()) ?_ _).trans ?_
    · exact (Straight.pass (x := false) rfl _).trans rfl
    refine (Straight.pass (x := 0#usize) ?_ _).trans rfl
    unfold bald_resolve_map_walk.MapWalk.advance_loop0
    rw [unroll_loop]
    refine (Straight.pass (x := ControlFlow.done 0#usize) ?_ _).trans rfl
    unfold bald_resolve_map_walk.MapWalk.advance_loop0.body
    exact (Straight.pass no _).trans rfl
  have keyed : (nameRef 4#usize).key = ok 1#usize := (single 4#usize (.inl rfl) (by decide)).2.2.2
  have other_visit : core.cmp.PartialEq.ne.trait_default bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialEqVisit (scan w).visited first_visit = ok true := by
    exact (Straight.pass (x := false) rfl _).trans rfl
  unfold bald_resolve_extract_drain.has_turn
  refine (Straight.pass packs _).trans ?_
  refine (Straight.pass over _).trans ?_
  refine (Straight.pass (x := (false, chosen.map_walk)) rfl _).trans ?_
  refine (Straight.pass (x := (true, chosen.group_passes)) rfl _).trans ?_
  refine (Straight.pass (x := ask) (by simp [Slice.index_usize, eq]) _).trans ?_
  refine (Straight.pass (x := target) target_ _).trans ?_
  refine (Straight.pass (x := false) (by simp [Slice.index_usize, flags, et]) _).trans ?_
  refine (Straight.pass walks _).trans ?_
  have cause : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice ((Slice Std.U8) × bald_resolve_extract_types.WhyReferrer))
      causes.deref 0#usize = ok (some (spelt, .File 0#u32)) := by
    simp [causes, vec, alloc.vec.Vec.deref, core.slice.Slice.get]
  refine (Straight.pass cause _).trans ?_
  refine (Straight.pass (x := some spelt) ((Straight.pass (x := spelt) rfl _).trans rfl) _).trans ?_
  refine (Straight.pass (x := (true, chosen.map_walk)) rfl _).trans ?_
  refine (ite_eq_left rfl).trans ?_
  refine (Straight.pass (x := true) other_visit _).trans ?_
  refine (Straight.pass (x := (first_visit, seen)) ?_ _).trans ?_
  · refine (Straight.pass (x := seen) ?_ _).trans rfl
    exact (Straight.pass (x := (⟨[]⟩ : std.collections.hash.set.HashSet Std.Usize)) rfl _).trans rfl
  refine (Straight.pass (x := order) rfl _).trans ?_
  refine (Straight.pass keyed _).trans ?_
  refine (Straight.pass (x := false) rfl _).trans ?_
  refine (Straight.pass (x := true) ?_ _).trans rfl
  refine (Straight.pass (single 4#usize (.inl rfl) (by decide)).2.2.1 _).trans ?_
  exact (Straight.pass (x := false) rfl _).trans rfl

/-- The member that the round loads. -/
theorem wants : ∃ i : Std.Usize, i.val = 2 ∧ ask.wanted (table 0#u8 0#u8) (flags false false) = ok (some i) := by
  have entry_ : archives.entry 1 = some ask.entry := rfl
  obtain ⟨res, run, some_, none_⟩ := DrainChoice.wanted_exact (e := ask) (live := [user]) (d := ⟨user, ⟨1, false⟩, false⟩) (m := mem 3#u32)
    (starts_at.bytes 1 ask entry_) rfl rfl rfl (.inl rfl) rfl (flags false false) (by simp [flags, number, mem])
  rcases some_ with rfl | ⟨i, rfl, ei⟩
  · have := none_.mp rfl
    rcases this with (h | ⟨h | h, -⟩) | h
    · cases h
    · cases h
    · cases h
    · simp [flags, number, mem] at h
  · exact ⟨i, ei, run⟩

theorem admitted (i : Std.Usize) : bald_resolve_extract_chosen.Chosen.admits turned (table 0#u8 0#u8) ask i = ok (true, turned) := by
  have dup := (single 4#usize (.inl rfl) (by decide)).2.2.1
  have multi := (single 4#usize (.inl rfl) (by decide)).2.1
  unfold bald_resolve_extract_chosen.Chosen.admits
  refine (Straight.pass (x := order) rfl _).trans ?_
  refine (Straight.pass dup _).trans ?_
  refine (Straight.pass rfl _).trans ?_
  exact (Straight.pass multi _).trans rfl

theorem strongest_snoc (live : List Object) (o : Object) (k : Nat) :
    SeedNeeds.strongest (live ++ [o]) k = max (SeedNeeds.strongest live k) (SeedNeeds.strongest [o] k) := by
  have fold (l : List Nat) (n : Nat) : l.foldr max n = max (l.foldr max 0) n := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.foldr_cons]; rw [ih]; omega
  unfold SeedNeeds.strongest
  rw [List.flatMap_append, List.filter_append, List.map_append, List.foldr_append, fold]

/-- After the second member is loaded, name 1 has a strong definition. -/
theorem raises : raise (table 0#u8 0#u8) (row 4#usize) (table 3#u8 0#u8) := by
  intro live flags flags' i o at_ ho hr hf
  have two : i.val = 2 := by
    rcases rows_ hr with ⟨-, e⟩ | ⟨e, -⟩
    · have e := congrArg (fun r : Row => r.2.2.val) e
      simp [row, nameRef] at e
    · exact e
  rw [two] at ho hf
  cases ho
  have byte (k : Nat) (q : SeedNeeds.Entry) (h : archives.entry k = some q.entry) : SeedNeeds.strongest live k = 0 := by
    obtain ⟨-, r, s, b, most⟩ := at_.bytes k q h
    unfold SeedNeeds.bytes at b
    rcases entries h with ⟨rfl, e⟩ | ⟨rfl, e⟩
    all_goals
      rw [show SeedNeeds.label q = label q.entry from rfl, e] at b
      simp [table, vec, label, nameRef, pair] at b
      omega
  refine { toBuilt := built _ _, bytes := fun k q h => ?_, inside := fun i o h => ?_, flag := fun i o h => ?_ }
  · have zero := byte k q h
    rcases entries h with ⟨rfl, e⟩ | ⟨rfl, e⟩
    all_goals
      unfold SeedNeeds.Records SeedNeeds.bytes
      rw [strongest_snoc, zero, show SeedNeeds.label q = label q.entry from rfl, e]
      refine ⟨by decide, _, 0, ?_, Nat.max_eq_left (Nat.zero_le _)⟩
      simp [table, vec, label, nameRef, pair, SeedNeeds.strongest, SeedNeeds.level, giver, object, define, Defn.weak]
  · rw [hf, List.length_set]; exact at_.inside i o h
  · rw [hf, List.mem_append, List.getElem?_set]
    rcases members_ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_right (by decide), at_.flag 1 other rfl]
      simp [show other ≠ giver by decide]
    · have := at_.inside 2 giver rfl
      simp [this]

/-! What the loading step does. -/

def names : core.ops.function.Fn Unit (Slice Std.U8) (Option (Slice Std.U8)) := ⟨⟨⟨fun _ _ => ok none⟩, fun f _ => ok (none, f)⟩, fun _ _ => ok none⟩

/-- The walk over the one row. -/
def rows : core.iter.traits.iterator.Iterator (List Std.Usize) Std.Usize := { next := fun l => ok (l.head?, l.tail) }

private theorem index_8 : ∃ n : Std.Usize, (0#usize + 8#usize : Result Std.Usize) = ok n ∧ Std.Usize.wrapping_add 0#usize 8#usize = n ∧ n.val = 8 :=
  Straight.plusSize 0#usize 8#usize (by show 0 + 8 ≤ _; scalar_tac)

/-- The items of a slice, one after the other. -/
theorem item_next {T : Type} (s : Slice T) (k : Nat) :
    core.slice.iter.IteratorSliceIter.next (⟨s, k⟩ : core.slice.iter.Iter T) = ok (s.val[k]?, ⟨s, if k < s.val.length then k + 1 else k⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases h : k < s.val.length
  · rw [dite_eq_left (show k < s.len.val from h)]
    simp [h]
    rfl
  · rw [dite_eq_right (show ¬ k < s.len.val from h)]
    simp [h]

/-- A name of one member is not written down. -/
theorem nothing_recorded (t : LazyTable) (r : bald_resolve_extract_drain.OrderedRecord) (c : Chosen) (d : bald_resolve_lazy_buffers.seen.DefinitionSet) :
    bald_resolve_extract_symbols.raise_and_record_definitions (ServeScan.writer (σ := Unit)) t (row 4#usize) r c d = ok (.Ok (), c, d) := by
  obtain ⟨-, multi, dup, -⟩ := single 4#usize (.inl rfl) (by decide)
  obtain ⟨eight, a1, a2, e8⟩ := index_8
  let symbols := (row 4#usize).1
  let entries := (row 4#usize).2.2
  have es : symbols.val = [.StrongDef spelt] := by simp [symbols, row]
  have ee : entries.val = [some (nameRef 4#usize)] := by simp [entries, row]
  let start : ScanRecord.Pairs := ⟨⟨⟨symbols, 0⟩, ⟨entries, 0⟩⟩, 0#usize⟩
  let after : ScanRecord.Pairs := ⟨⟨⟨symbols, 1⟩, ⟨entries, 1⟩⟩, 1#usize⟩
  have n1 : core.iter.adapters.enumerate.IteratorEnumerate.next ScanRecord.pairs start = ok (some (0#usize, (.StrongDef spelt, some (nameRef 4#usize))), after) := by
    have zip : ScanRecord.pairs.next start.iter = ok (some (.StrongDef spelt, some (nameRef 4#usize)), after.iter) := by
      show core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
      unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      refine (Straight.pass (item_next symbols 0) _).trans ?_
      rw [es]
      refine (Straight.pass (item_next entries 0) _).trans ?_
      rw [ee]
      rfl
    obtain ⟨n, add, -, en⟩ := Straight.plusSize 0#usize 1#usize (by show 0 + 1 ≤ _; scalar_tac)
    have en : n = 1#usize := UScalar.eq_of_val_eq en
    subst en
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
    refine (Straight.pass zip _).trans ?_
    exact (Straight.pass add _).trans rfl
  have n2 : ∃ last, core.iter.adapters.enumerate.IteratorEnumerate.next ScanRecord.pairs after = ok (none, last) := by
    obtain ⟨last, zip⟩ : ∃ last, ScanRecord.pairs.next after.iter = ok (none, last) := by
      refine ⟨⟨⟨symbols, 1⟩, ⟨entries, 1⟩⟩, ?_⟩
      show core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
      unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      refine (Straight.pass (item_next symbols 1) _).trans ?_
      rw [es]
      rfl
    refine ⟨⟨last, 1#usize⟩, ?_⟩
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
    exact (Straight.pass zip _).trans rfl
  obtain ⟨last, n2⟩ := n2
  unfold bald_resolve_extract_symbols.raise_and_record_definitions bald_resolve_extract_symbols.raise_with
  refine (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter AppendRows.Symbol)) rfl _).trans ?_
  refine (Straight.pass (x := start.iter) ((Straight.pass (x := (⟨entries, 0⟩ : core.slice.iter.Iter (Option Name))) rfl _).trans rfl) _).trans ?_
  refine (Straight.pass (x := start) rfl _).trans ?_
  unfold bald_resolve_extract_symbols.raise_with_loop
  rw [unroll_loop]
  refine (Straight.pass (x := ControlFlow.cont (after, c, d)) ?_ _).trans ?_
  · unfold bald_resolve_extract_symbols.raise_with_loop.body
    refine (Straight.pass n1 _).trans ?_
    refine (Straight.pass (x := eight) (by first | exact a1 | exact congrArg ok a2) _).trans ?_
    refine (Straight.pass (x := none) (by simp [core.slice.Slice.get, e8]) _).trans ?_
    refine (Straight.pass (x := ()) rfl _).trans ?_
    refine (Straight.pass (x := some Definition.Real) rfl _).trans ?_
    refine (Straight.pass (x := Definition.Real) ((Straight.pass (x := ()) rfl _).trans rfl) _).trans ?_
    refine (ite_eq_left rfl).trans ?_
    refine (Straight.pass multi _).trans ?_
    refine (Straight.pass (x := (c, d)) ((Straight.pass dup _).trans rfl) _).trans ?_
    exact (Straight.pass (x := none) rfl _).trans rfl
  · show loop _ _ = _
    rw [unroll_loop]
    refine (Straight.pass (x := ControlFlow.done (.Ok (), c, d)) ?_ _).trans rfl
    unfold bald_resolve_extract_symbols.raise_with_loop.body
    exact (Straight.pass n2 _).trans rfl

/-- The member asks for nothing. -/
theorem nothing_asked (t : LazyTable) (c : Chosen) (i : Std.Usize) (fl : Slice Bool) (queue : alloc.vec.Vec SeedNeeds.Entry) (cs : AppendRows.Causes) :
    bald_resolve_extract_symbols.append_rows false names rows t c (row 4#usize) [0#usize] () true i fl queue cs = ok (.Ok (), cs, queue) := by
  unfold bald_resolve_extract_symbols.append_rows
  refine (Straight.pass (r := bald_input_types.FileId.from_usize_unchecked i) (x := 0#u32) ?_ _).trans ?_
  · rfl
  unfold bald_resolve_extract_symbols.append_rows_loop
  rw [unroll_loop]
  refine (Straight.pass (x := ControlFlow.cont (([] : List Std.Usize), queue, cs)) ?_ _).trans ?_
  · unfold bald_resolve_extract_symbols.append_rows_loop.body
    refine (Straight.pass (x := (some 0#usize, [])) rfl _).trans ?_
    refine (Straight.pass (x := .StrongDef spelt) (by simp [Slice.index_usize]) _).trans ?_
    refine (Straight.pass (x := some (nameRef 4#usize)) (by simp [Slice.index_usize]) _).trans ?_
    rfl
  · show loop _ _ = _
    rw [unroll_loop]
    refine (Straight.pass (x := ControlFlow.done (.Ok (), cs, queue)) ?_ _).trans rfl
    unfold bald_resolve_extract_symbols.append_rows_loop.body
    exact (Straight.pass (x := (none, [])) rfl _).trans rfl

/-- The loading step takes the second member. -/
theorem round_takes (i : Std.Usize) (ei : i.val = 2) (queue : alloc.vec.Vec SeedNeeds.Entry) :
    ServeScan.Takes (σ := Unit) members names none (table 0#u8 0#u8) (table 3#u8 0#u8) () () true ask i queue causes 0#usize (flags false false) turned seen (.Ok (some i))
      turned causes queue (flags false true) seen where
  inside := by simp [flags, ei]
  flag := by simp [flags, ei]
  what := by
    refine .inr ⟨row 4#usize, by show ok (rowOf i) = _; rw [rowOf, ite_eq_right (by omega), ite_eq_left ei], none, turned, some (spelt, bald_resolve_extract_types.WhyReferrer.File (0#u32)), turned, none, 1#usize,
      .Lld, .Ok (), turned, ?_, ?_, rfl, ?_, ?_, nothing_recorded _ _ _ _, (), .Ok (), List Std.Usize, rows, [0#usize], [0#usize], rfl, .some rfl (.none rfl), ?_,
      nothing_asked _ _ _ _ _ _, rfl⟩
    · unfold bald_resolve_extract_chosen.Chosen.note_lld_pick
      exact (Straight.pass (x := false) rfl _).trans rfl
    · have cause : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice ((Slice Std.U8) × bald_resolve_extract_types.WhyReferrer))
          causes.deref 0#usize = ok (some (spelt, .File 0#u32)) := by
        simp [causes, vec, alloc.vec.Vec.deref, core.slice.Slice.get]
      unfold bald_resolve_extract_chosen.reasons.Chosen.extraction_cause
      refine (Straight.pass cause _).trans ?_
      exact (Straight.pass (x := some (spelt, bald_resolve_extract_types.WhyReferrer.File (0#u32))) rfl _).trans rfl
    · unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.archive_start
      refine (Straight.pass (x := 1#u32) ?_ _).trans ?_
      · rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, table, order, vec, ei]
      · exact congrArg ok (UScalar.eq_of_val_eq (by rw [Std.U32.cast_Usize_val_eq]; rfl))
    · unfold bald_resolve_extract_chosen.Chosen.ordered_claim
      have pick : bald_resolve_extract_chosen.Chosen.scan_pick (table 0#u8 0#u8) ask i = ok false := by
        unfold bald_resolve_extract_chosen.Chosen.scan_pick
        exact (Straight.pass (single 4#usize (.inl rfl) (by decide)).2.1 _).trans rfl
      -- Only one of the two builds has the assertion.
      first
        | exact (Straight.pass pick _).trans rfl
        | exact (Straight.pass (x := true) rfl _).trans ((Straight.pass (x := ()) rfl _).trans ((Straight.pass pick _).trans rfl))
    · simp [ScanAppend.rowsOf, row]

/-- The loop notes that the member was loaded in this visit, the one in which the scan read it. -/
theorem notes (w : Waiting) (i : Std.Usize) (ei : i.val = 2) :
    ∃ c, bald_resolve_extract_drain.note_extracted members names (table 3#u8 0#u8) turned () () (visited w) first_visit i = ok (c, visited w) := by
  obtain ⟨s, put⟩ : ∃ s, Slice.update (alloc.vec.Vec.deref_mut (vec [(⟨4#u32, 0#u32, 0#u32⟩ : Visit), ⟨4#u32, 0#u32, 1#u32⟩, ⟨4#u32, 0#u32, 1#u32⟩])).1 i first_visit = ok s := by
    obtain ⟨s, run, -⟩ := Straight.result (Slice.update_spec (alloc.vec.Vec.deref_mut (vec [(⟨4#u32, 0#u32, 0#u32⟩ : Visit), ⟨4#u32, 0#u32, 1#u32⟩, ⟨4#u32, 0#u32, 1#u32⟩])).1 i first_visit
      (by
        have three : (vec [(⟨4#u32, 0#u32, 0#u32⟩ : Visit), ⟨4#u32, 0#u32, 1#u32⟩, ⟨4#u32, 0#u32, 1#u32⟩]).val.length = 3 := by simp [vec]
        show i.val < (vec [(⟨4#u32, 0#u32, 0#u32⟩ : Visit), ⟨4#u32, 0#u32, 1#u32⟩, ⟨4#u32, 0#u32, 1#u32⟩]).val.length
        rw [ei, three]; decide))
    exact ⟨s, run⟩
  have r : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) order.rank i = ok 4#u32 := by
    rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, order, vec, ei]
  have a : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) order.start i = ok 1#u32 := by
    rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, order, vec, ei]
  obtain ⟨back, mutable, walk, idle⟩ : ∃ back, bald_resolve_extract_chosen.Chosen.visits_mut turned = ok (some (alloc.vec.Vec.deref_mut (vec [(⟨4#u32, 0#u32, 0#u32⟩ : Visit), ⟨4#u32, 0#u32, 1#u32⟩, ⟨4#u32, 0#u32, 1#u32⟩])).1, back) ∧
      (back (some s)).map_walk = chosen.map_walk ∧ (back (some s)).group_passes = .Inactive := by
    refine ⟨fun o => { turned with order := .Scan ((alloc.vec.Vec.deref_mut (vec [(⟨4#u32, 0#u32, 0#u32⟩ : Visit), ⟨4#u32, 0#u32, 1#u32⟩, ⟨4#u32, 0#u32, 1#u32⟩])).2
      (match o with | some s2 => s2 | _ => (alloc.vec.Vec.deref_mut (vec [(⟨4#u32, 0#u32, 0#u32⟩ : Visit), ⟨4#u32, 0#u32, 1#u32⟩, ⟨4#u32, 0#u32, 1#u32⟩])).1)) }, ?_, rfl, rfl⟩
    unfold bald_resolve_extract_chosen.Chosen.visits_mut
    exact (Straight.pass (x := alloc.vec.Vec.deref_mut (vec [(⟨4#u32, 0#u32, 0#u32⟩ : Visit), ⟨4#u32, 0#u32, 1#u32⟩, ⟨4#u32, 0#u32, 1#u32⟩])) rfl _).trans rfl
  have equal : bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialOrdVisit.partial_cmp first_visit ⟨4#u32, 0#u32, 1#u32⟩ = ok (some Ordering.eq) := by
    unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialOrdVisit.partial_cmp
    refine (Straight.pass (x := Ordering.eq) ?_ _).trans rfl
    unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpOrd.cmp
    refine (Straight.pass (x := Ordering.eq) rfl _).trans ?_
    exact (Straight.pass (x := Ordering.eq) rfl _).trans rfl
  apply Exists.intro
  · unfold bald_resolve_extract_drain.note_extracted
    refine (Straight.pass (x := order) rfl _).trans ?_
    refine (Straight.pass mutable _).trans ?_
    refine (Straight.pass (x := back (some s)) ((Straight.pass put _).trans rfl) _).trans ?_
    refine (Straight.pass (x := first_visit) ((Straight.pass r _).trans ((Straight.pass a _).trans rfl)) _).trans ?_
    refine (Straight.pass (x := false) ?_ _).trans ?_
    · exact (Straight.pass equal _).trans rfl
    refine (Straight.pass (x := ((back (some s)).load_at, visited w)) rfl _).trans ?_
    refine (Straight.pass (x := some (row 4#usize)) (by show ok (rowOf i) = _; rw [rowOf, ite_eq_right (by omega), ite_eq_left ei]) _).trans ?_
    refine (Straight.pass (x := chosen.map_walk) ?_ _).trans ?_
    · rw [walk]
      refine (Straight.pass (x := ()) rfl _).trans ?_
      refine (Straight.pass (x := 0#u32) rfl _).trans ?_
      exact (Straight.pass (x := ()) rfl _).trans rfl
    exact (Straight.pass (x := .Inactive) (by rw [idle]; rfl) _).trans rfl

/-- The loaded member asked for nothing, so nothing new waits. -/
theorem nothing_new (w : Waiting) (q : Slice SeedNeeds.Entry) (eq : q.val = [ask]) (i : Std.Usize) (fl : Slice Bool) :
    ∃ q', bald_resolve_extract_drain.wait_for_next_visits members (table 3#u8 0#u8) () (q, fl) (visited w) (first_visit, 0#u32, 0#usize) (i, 1#usize) =
      ok (q', visited w) ∧ q'.val = [ask] := by
  obtain ⟨s, back, cut, es, put⟩ : ∃ s back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice SeedNeeds.Entry) q { start := 1#usize } = ok (s, back) ∧
      s.val = [] ∧ (back s).val = [ask] := by
    refine ⟨q.drop 1#usize, _, by
      unfold core.slice.index.Slice.index_mut
      show core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut _ _ = _
      unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
      rw [ite_eq_left (by show 1 ≤ q.val.length; rw [eq]; decide)], by simp [eq], ?_⟩
    simp [eq, List.setSlice!]
  let iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut SeedNeeds.Entry) := ⟨⟨s, 0⟩, 0#usize⟩
  obtain ⟨restore, next, same⟩ : ∃ restore, core.iter.adapters.enumerate.IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut SeedNeeds.Entry) iter =
      ok (none, iter, restore) ∧ (restore iter none).iter.slice = s := by
    have stop : (core.iter.traits.iterator.IteratorSliceIterMut SeedNeeds.Entry).next ⟨s, 0⟩ = ok (none, ⟨s, 0⟩, fun it _ => it) := by
      show core.slice.iter.IteratorIterMut.next _ = _
      unfold core.slice.iter.IteratorIterMut.next
      rw [dite_eq_right (by show ¬ 0 < s.val.length; rw [es]; decide)]
    refine ⟨fun later y => { later with iter := later.iter }, ?_, rfl⟩
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next_mut
    exact (Straight.pass stop _).trans rfl
  refine ⟨back (restore iter none).iter.slice, ?_, by rw [same]; exact put⟩
  unfold bald_resolve_extract_drain.wait_for_next_visits
  refine (Straight.pass (x := order) rfl _).trans ?_
  refine (Straight.pass cut _).trans ?_
  refine (Straight.pass (x := ((⟨s, 0⟩ : core.slice.iter.IterMut SeedNeeds.Entry), core.slice.iter.IterMut.slice)) rfl _).trans ?_
  refine (Straight.pass (x := (iter, core.iter.adapters.enumerate.Enumerate.iter)) rfl _).trans ?_
  refine (Straight.pass (x := (visited w, restore iter none)) ?_ _).trans rfl
  unfold bald_resolve_extract_drain.wait_for_next_visits_loop
  rw [unroll_loop]
  refine (Straight.pass (x := ControlFlow.done (visited w, restore iter none)) ?_ _).trans rfl
  unfold bald_resolve_extract_drain.wait_for_next_visits_loop.body
  exact (Straight.pass next _).trans rfl
#print axioms round_takes
end ScanWitness
