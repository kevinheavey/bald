import PresentDefinitionImages

/-! The next use of a placed definition in the planner, keep_jumps. Restrict
to old.present = Some: the planner does not call this for folded-only maps.
The list of keys enumerates defined (any order); extra keys are harmless.
The address array is after placement, which may have remapped array bases.
As in the previous module we project successful arithmetic onto UInt64. -/
namespace PresentDefinitionJumps
open PresentDefinitions PresentDefinitionImages

abbrev Jump := UInt64 × UInt64
abbrev Bases := Nat → Option UInt64

variable {Name : Type}
variable (t : Tables Name) (present address : Bases) (s : State Name)

def candidate (n : Name) : Option Jump := do
  let p ← s.defined n
  let _ ← present p.section
  let base ← address p.section
  let jump ← t.pinned n
  if jump.2 = base + p.value then some jump else none

def add (acc : List Jump) (n : Name) : List Jump :=
  match candidate t present address s n with
  | none => acc
  | some j => if j ∈ acc then acc else acc ++ [j]

def keep (keys : List Name) (initial : List Jump) :=
  keys.foldl (add t present address s) initial

theorem candidate_iff (n : Name) (j : Jump) :
    candidate t present address s n = some j ↔
      ∃ p old base, s.defined n = some p ∧ present p.section = some old ∧
        address p.section = some base ∧ t.pinned n = some j ∧ j.2 = base + p.value := by
  cases h : s.defined n with
  | none => simp [candidate, h]
  | some p =>
    cases a : present p.section <;> cases b : address p.section <;> cases c : t.pinned n <;>
      simp [candidate, h, a, b, c] <;> grind

theorem mem_keep (keys : List Name) (initial : List Jump) (j : Jump) :
    j ∈ keep t present address s keys initial ↔
      j ∈ initial ∨ ∃ n ∈ keys, candidate t present address s n = some j := by
  unfold keep
  induction keys generalizing initial with
  | nil => simp
  | cons n ns ih =>
    rw [List.foldl_cons, ih]
    unfold add
    split
    · grind
    · split <;> grind

theorem nodup (keys : List Name) (initial : List Jump) (h : initial.Nodup) :
    (keep t present address s keys initial).Nodup := by
  unfold keep
  induction keys generalizing initial with
  | nil => exact h
  | cons n ns ih =>
    apply ih
    unfold add
    split
    · exact h
    · split
      · exact h
      · simp_all [List.nodup_append]
        grind

variable [DecidableEq Name] (claimed : Name → Bool) (xs : List (Symbol Name))

/-- The projection of relink's state.objects.flat_map(names) onto one
query. Collecting into the map keeps the last moved record, skipping
stationary entries even when they occur after a moved one. -/
structure Record (Name : Type) where
  name : Name
  entry : UInt64
  body : UInt64

def update (n : Name) (a : Option Jump) (r : Record Name) :=
  if r.name = n ∧ r.body ≠ r.entry then some (r.entry, r.body) else a

def pins (objects : List (List (Record Name))) (n : Name) :=
  objects.flatten.foldl (update n) none

private theorem recorded (rs : List (Record Name)) (n : Name) (a : Option Jump) (j : Jump)
    (got : rs.foldl (update n) a = some j) :
    a = some j ∨ (⟨n, j.1, j.2⟩ : Record Name) ∈ rs ∧ j.2 ≠ j.1 := by
  induction rs generalizing a with
  | nil => exact .inl got
  | cons r rs ih =>
    rcases ih _ got with last | fromTail
    · unfold update at last
      split at last
      · right
        cases r
        simp_all
        grind
      · exact .inl last
    · exact .inr ⟨List.mem_cons_of_mem _ fromTail.1, fromTail.2⟩

theorem recorded_jump (objects : List (List (Record Name))) (n : Name) (j : Jump)
    (got : pins objects n = some j) :
    (∃ obj ∈ objects, (⟨n, j.1, j.2⟩ : Record Name) ∈ obj) ∧ j.2 ≠ j.1 := by
  obtain ⟨mem, diff⟩ := (recorded objects.flatten n none j got).resolve_left (by simp)
  exact ⟨List.mem_flatten.mp mem, diff⟩

abbrev result := definitionsOf (image t) claimed xs

/-- A supplied name whose placed address differs from its global needs a
jump. When its section stays in place, that very pair reaches plan.thunks. -/
theorem retained (keys : List Name) (initial : List Jump) {n p base}
    (seen : n ∈ keys) (old : t.present = some present)
    (found : (result t claimed xs).defined n = some p)
    (placed : present p.section = some base) (same : address p.section = some base)
    (indirect : (image t).globals n ≠ some (base + p.value)) :
    ∃ entry, (image t).globals n = some entry ∧
      t.pinned n = some (entry, base + p.value) ∧
      (entry, base + p.value) ∈ keep t present address (result t claimed xs) keys initial := by
  have atBase : (image t).present p.section = some base := by simp [image, old, placed]
  obtain ⟨entry, global, jump⟩ :=
    (definitions_sound (image t) claimed xs n p base found atBase).resolve_left indirect
  refine ⟨entry, global, jump, (mem_keep ..).mpr (.inr ⟨n, seen, ?_⟩)⟩
  exact (candidate_iff ..).mpr ⟨p, base, base, found, placed, same, jump, rfl⟩

/-- Every newly added thunk is backed by an actual supplied image name and
its rewritten global, and still targets the address after placement. -/
theorem backed (keys : List Name) (initial : List Jump) {j : Jump}
    (old : t.present = some present)
    (kept : j ∈ keep t present address (result t claimed xs) keys initial)
    (new : j ∉ initial) :
    ∃ n ∈ keys, ∃ p base, (result t claimed xs).defined n = some p ∧
      t.pinned n = some j ∧ (image t).globals n = some j.1 ∧
      address p.section = some base ∧ j.2 = base + p.value ∧ ∃ v, Source t n v := by
  obtain ⟨n, seen, hit⟩ := ((mem_keep ..).mp kept).resolve_left new
  obtain ⟨p, was, base, found, placed, now, jump, dest⟩ := (candidate_iff ..).mp hit
  have atBase : (image t).present p.section = some was := by simp [image, old, placed]
  obtain ⟨asked, used, v, src, _⟩ := definitions_from_image t claimed xs found atBase
  refine ⟨n, seen, p, base, found, jump, ?_, now, dest, v, src⟩
  unfold image
  simp only [used, Bool.false_eq_true, ↓reduceIte, lookup, asked, single, jump]
  rcases src with row | ⟨row, extraRow⟩
  · simp [row, classify]
  · simp [row, classify, extraRow]

/-- The non-direct case goes all the way back to a recorded movement
in some object, and forward to the thunk list on unchanged placement. -/
theorem recorded_and_kept (objects : List (List (Record Name))) (keys : List Name)
    (initial : List Jump) {n p base} (records : t.pinned = pins objects)
    (seen : n ∈ keys) (old : t.present = some present)
    (found : (result t claimed xs).defined n = some p)
    (placed : present p.section = some base) (same : address p.section = some base)
    (indirect : (image t).globals n ≠ some (base + p.value)) :
    ∃ entry, (image t).globals n = some entry ∧
      (∃ obj ∈ objects, (⟨n, entry, base + p.value⟩ : Record Name) ∈ obj) ∧
      (entry, base + p.value) ∈ keep t present address (result t claimed xs) keys initial := by
  obtain ⟨entry, global, jump, kept⟩ :=
    retained t present address claimed xs keys initial seen old found placed same indirect
  rw [records] at jump
  exact ⟨entry, global, (recorded_jump objects n _ jump).1, kept⟩

example : pins [[⟨"f", 10, 20⟩], [⟨"g", 50, 60⟩, ⟨"f", 10, 30⟩, ⟨"f", 40, 40⟩]]
    "f" = some (10, 30) := by decide

end PresentDefinitionJumps
/-- info: 'PresentDefinitionJumps.candidate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionJumps.candidate_iff
/-- info: 'PresentDefinitionJumps.mem_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionJumps.mem_keep
/-- info: 'PresentDefinitionJumps.nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionJumps.nodup
/-- info: 'PresentDefinitionJumps.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionJumps.retained
/-- info: 'PresentDefinitionJumps.backed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionJumps.backed
/-- info: 'PresentDefinitionJumps.recorded_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionJumps.recorded_jump
/-- info: 'PresentDefinitionJumps.recorded_and_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitionJumps.recorded_and_kept
