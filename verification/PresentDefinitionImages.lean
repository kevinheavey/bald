import PresentDefinitions

/-! From decoded ELF rows to the image used by definitions_of. See
PresentDefinitionImages.py for comparison with a Bald link. We assume successful
decoding, exact byte-name lookups and a coherent cache (including parallel
queries). Fingerprints only prune the search. The three supplemental searches
are supplied as their per-name answers, before the pinned-address rewrite. -/
namespace PresentDefinitionImages

open PresentDefinitions

structure Row (Name : Type) where
  name : Name
  value : UInt64
  isLocal : Bool
  isDefault : Bool
  undefined : Bool
  tls : Bool

variable {Name : Type} [DecidableEq Name]

/-- One exact query after the tag prefilter. Hidden locals remain eligible. -/
def hit (start : Option UInt64) (n : Name) (r : Row Name) : Option UInt64 :=
  if r.name = n ∧ !(r.isLocal && r.isDefault) ∧ !r.undefined then
    some (if r.tls then start.getD 0 + r.value else r.value)
  else none

/-- Projection of bald_size_readers::single at a key. Outer none means absent,
some none means ambiguous, even for two rows with the same value. -/
abbrev Answer := Option (Option UInt64)

def insert (a : Answer) (v : UInt64) : Answer :=
  some (if a.isSome then none else some v)

def classify : List UInt64 → Answer
  | [] => none
  | [v] => some (some v)
  | _ :: _ :: _ => some none

theorem single (vs : List UInt64) : vs.foldl insert none = classify vs := by
  have many (xs : List UInt64) : xs.foldl insert (some none) = some none := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  match vs with
  | [] | [_] => rfl
  | _ :: _ :: xs => exact many xs

structure Tables (Name : Type) where
  rows : List (Row Name)
  start : Option UInt64 := none
  queried : Name → Bool
  copied : Name → Answer := fun _ => none
  folded : Name → Option UInt64 := fun _ => none
  localized : Name → Option UInt64 := fun _ => none
  pinned : Name → Option (UInt64 × UInt64) := fun _ => none
  unused : Name → Bool := fun _ => false
  present : Option (Nat → Option UInt64)
  foldedSections : Nat → Option UInt64 := fun _ => none

variable (t : Tables Name)

def values (n : Name) := t.rows.filterMap (hit t.start n)

def extra (n : Name) : Answer :=
  t.copied n <|> (t.folded n).map some <|> (t.localized n).map some

def lookup (n : Name) : Answer :=
  if t.queried n then
    ((values t n).foldl insert none <|> extra t n).map fun a =>
      a.map fun v => ((t.pinned n).map Prod.fst).getD v
  else none

/-- The planner refuses ambiguity *before* removing unused names. The projection
below is used on success. A present map shadows folded sections as a whole. -/
def image : Image Name where
  present := t.present.getD t.foldedSections
  globals := fun n => if t.unused n then none else (lookup t n).join
  jumps := t.pinned

theorem ambiguous (n : Name) (asked : t.queried n = true) (a b vs)
    (dup : values t n = a :: b :: vs) : lookup t n = some none := by
  unfold lookup
  rw [single, dup]
  simp [asked, classify]

def Source (n : Name) (v : UInt64) : Prop :=
  values t n = [v] ∨ (values t n = [] ∧ extra t n = some (some v))

/-- A pin rewrites a real entry, never supplies a missing one. In the pinned
case it is the entry point or the destination, not necessarily the row value,
that a placed symbol must match. -/
theorem has_iff (n : Name) (addr : UInt64) :
    Has (image t) n addr ↔ t.queried n = true ∧ t.unused n = false ∧
      ∃ v, Source t n v ∧
        match t.pinned n with
        | none => addr = v
        | some (entry, dest) => addr = entry ∨ addr = dest := by
  cases q : t.queried n <;> cases u : t.unused n <;>
    simp [Has, image, lookup, q, u, single]
  cases h : values t n with
  | nil =>
    cases e : extra t n with
    | none => simp [classify, Source, h, e]
    | some a =>
      cases a <;> cases t.pinned n <;>
        simp [classify, Source, h, e, Prod.ext_iff, eq_comm]
  | cons v vs =>
    cases vs <;> cases t.pinned n <;>
      simp [classify, Source, h, Prod.ext_iff, eq_comm]

theorem definitions_from_image (claimed : Name → Bool) (xs : List (Symbol Name)) {n p base}
    (found : (definitionsOf (image t) claimed xs).defined n = some p)
    (placed : (image t).present p.section = some base) :
    t.queried n = true ∧ t.unused n = false ∧
      ∃ v, Source t n v ∧
        match t.pinned n with
        | none => base + p.value = v
        | some (entry, dest) => base + p.value = entry ∨ base + p.value = dest :=
  (has_iff t _ _).mp (definitions_sound (image t) claimed xs n p base found placed)

/-- For a plain image even a single changed offset cannot claim the name,
irrespective of previous objects or the fresh-section decision. -/
theorem changed (s : State Name) (x : Symbol Name) {base v}
    (placed : (image t).present x.atSection.section = some base)
    (row : values t x.name = [v]) (plain : t.pinned x.name = none)
    (moved : base + x.atSection.value ≠ v) : step (image t) s x = s := by
  apply rejected _ _ _ placed
  simp [has_iff, Source, row, plain, moved]

/-- Even if every fingerprint collides, a selected bucket followed by the
exact name check has precisely the same hits. The selection may include any
other queries. Zero (ineligible or unreadable) is never selected. -/
theorem selected_hits (n : Name) (tag : Name → UInt16) (selected : UInt16 → Bool)
    (wanted : selected (tag n) = true) (zero : selected 0 = false) :
    (t.rows.filterMap fun r =>
      let key := if !(r.isLocal && r.isDefault) && !r.undefined then tag r.name else 0
      if selected key && decide (r.name = n) then
        some (if r.tls then t.start.getD 0 + r.value else r.value)
      else none) = values t n := by
  unfold values
  congr 1
  funext r
  by_cases eq : r.name = n
  · cases a : r.isLocal <;> cases b : r.isDefault <;> cases c : r.undefined <;>
      simp [hit, a, b, c, eq, wanted, zero]
  · simp [hit, eq]

/-- Count occurrences, not distinct values: there is a matching row and no
other hit on either side of that occurrence. -/
theorem unique_row {n : Name} {v} (only : values t n = [v]) :
    ∃ before r after, t.rows = before ++ r :: after ∧ hit t.start n r = some v ∧
      (∀ s ∈ before, hit t.start n s = none) ∧ (∀ s ∈ after, hit t.start n s = none) := by
  unfold values at only
  generalize t.rows = rs at *
  induction rs with
  | nil => simp at only
  | cons r rs ih =>
    cases h : hit t.start n r with
    | some w =>
      simp [h] at only
      exact ⟨[], r, rs, rfl, only.1 ▸ h, by simp, only.2⟩
    | none =>
      obtain ⟨pre, s, post, e, found, left, right⟩ := ih (by simpa [h] using only)
      exact ⟨r :: pre, s, post, by simp [e], found, by simpa [h] using left, right⟩

/-- Plain placed definitions in the absence of a supplemental answer come
from exactly one eligible row of the output symbol table. -/
theorem plain_row (claimed : Name → Bool) (xs : List (Symbol Name)) {n p base}
    (found : (definitionsOf (image t) claimed xs).defined n = some p)
    (placed : (image t).present p.section = some base)
    (plain : t.pinned n = none) (ordinary : extra t n = none) :
    ∃ before r after, t.rows = before ++ r :: after ∧
      hit t.start n r = some (base + p.value) ∧
      (∀ s ∈ before, hit t.start n s = none) ∧ (∀ s ∈ after, hit t.start n s = none) := by
  obtain ⟨_, _, v, src, addr⟩ := definitions_from_image t claimed xs found placed
  simp [Source, ordinary] at src
  simp [plain] at addr
  exact unique_row t (addr.symm ▸ src)

/-- Positive counterpart of changed, including the claim bit. -/
theorem matching (s : State Name) (x : Symbol Name) {base}
    (placed : (image t).present x.atSection.section = some base)
    (row : values t x.name = [base + x.atSection.value]) (plain : t.pinned x.name = none)
    (asked : t.queried x.name = true) (used : t.unused x.name = false)
    (free : s.claimed x.name = false) :
    (step (image t) s x).defined x.name = some x.atSection ∧
      (step (image t) s x).claimed x.name = true := by
  apply accepted _ _ _ free placed
  simp [has_iff, Source, row, plain, asked, used]

private def fixture : Tables String where
  rows := [⟨"f", 3, true, true, false, false⟩, ⟨"f", 7, false, true, true, false⟩,
           ⟨"f", 8, true, false, false, true⟩]
  start := some (0 - 4)
  queried := fun _ => true
  present := some fun _ => none
  foldedSections := fun _ => some 99
  copied := fun _ => some (some 30)
  pinned := fun n => if n = "g" then some (60, 70) else none

-- The hidden TLS row wraps to four. It outranks a supplemental answer.
example : (image fixture).globals "f" = some 4 := by decide
example : (image fixture).present 1 = none := by decide
example : lookup { fixture with rows := fixture.rows ++ fixture.rows } "f" = some none := by decide
example : (image { fixture with unused := fun _ => true }).globals "f" = none := by decide
example : (image fixture).globals "g" = some 60 := by decide
example : own (image fixture) "g" 70 = true := by decide
example : own (image { fixture with copied := fun _ => none }) "g" 70 = false := by decide

end PresentDefinitionImages
/-- info: 'PresentDefinitionImages.single' does not depend on any axioms -/
#guard_msgs in
#print axioms PresentDefinitionImages.single
/-- info: 'PresentDefinitionImages.ambiguous' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PresentDefinitionImages.ambiguous
/-- info: 'PresentDefinitionImages.has_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionImages.has_iff
/-- info: 'PresentDefinitionImages.definitions_from_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionImages.definitions_from_image
/-- info: 'PresentDefinitionImages.changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionImages.changed
/-- info: 'PresentDefinitionImages.selected_hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionImages.selected_hits
/-- info: 'PresentDefinitionImages.unique_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionImages.unique_row
/-- info: 'PresentDefinitionImages.plain_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionImages.plain_row
/-- info: 'PresentDefinitionImages.matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionImages.matching
