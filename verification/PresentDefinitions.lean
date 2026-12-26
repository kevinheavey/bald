/-! The projection of `definitions_of` onto the section and value of each provided
name. Inputs are the nonlocal, in-section symbols after the discard test in a
successful run. For a section missing from `present`, leave the rest of the
planner free to skip, claim only, or provide. The present branch never consults
that decision. The maps are lookups, including the incoming claims of earlier
objects. See the comparison with the Rust function in check-relr-proof.sh. -/
namespace PresentDefinitions

structure Image (Name : Type) where
  present : Nat → Option UInt64
  globals : Name → Option UInt64
  jumps : Name → Option (UInt64 × UInt64)

structure Provided where
  «section» : Nat
  value : UInt64
  deriving DecidableEq

inductive Fresh where
  | skip | claim | provide

structure Symbol (Name : Type) where
  name : Name
  atSection : Provided
  fresh : Fresh := .skip

structure State (Name : Type) where
  claimed : Name → Bool
  defined : Name → Option Provided

variable {Name : Type} (i : Image Name)

/-- The short-circuit test before `claimed.insert`. UInt64 addition wraps. -/
def own (n : Name) (addr : UInt64) : Bool :=
  (i.globals n).any fun v => v == addr || i.jumps n == some (v, addr)

/-- A direct entry, or a call address with a recorded jump for this very name. -/
def Has (n : Name) (addr : UInt64) : Prop :=
  i.globals n = some addr ∨ ∃ v, i.globals n = some v ∧ i.jumps n = some (v, addr)

theorem own_iff (n : Name) (addr : UInt64) : own i n addr = true ↔ Has i n addr := by
  unfold own Has
  cases i.globals n <;> simp

variable [DecidableEq Name]

def action (x : Symbol Name) : Fresh :=
  match i.present x.atSection.section with
  | some base => if own i x.name (base + x.atSection.value) then Fresh.provide else .skip
  | none => x.fresh

def step (s : State Name) (x : Symbol Name) : State Name :=
  if s.claimed x.name then s else
    let taken := fun n => if n = x.name then true else s.claimed n
    match action i x with
    | .skip => s
    | .claim => { s with claimed := taken }
    | .provide => ⟨taken, fun n => if n = x.name then some x.atSection else s.defined n⟩

def definitionsOf (claimed : Name → Bool) (xs : List (Symbol Name)) :=
  xs.foldl (step i) ⟨claimed, fun _ => none⟩

/-- A losing copy cannot even block a later winner by claiming the name. -/
theorem rejected (s : State Name) (x : Symbol Name) {base}
    (old : i.present x.atSection.section = some base)
    (wrong : ¬Has i x.name (base + x.atSection.value)) : step i s x = s := by
  simp [step, action, old, own_iff, wrong]

def Sound (s : State Name) : Prop :=
  ∀ n p base, s.defined n = some p → i.present p.section = some base →
    Has i n (base + p.value)

private theorem preserves (s : State Name) (h : Sound i s) (x : Symbol Name) :
    Sound i (step i s x) := by
  intro n p base found old
  cases taken : s.claimed x.name with
  | true => exact h _ _ _ (by simpa [step, taken] using found) old
  | false =>
    cases act : action i x with
    | skip | claim => exact h _ _ _ (by simpa [step, taken, act] using found) old
    | provide =>
      by_cases same : n = x.name
      · subst n
        have eq : x.atSection = p := by simpa [step, taken, act] using found
        subst p
        simpa [action, old, own_iff] using act
      · exact h _ _ _ (by simpa [step, taken, act, same] using found) old

/-- Every returned entry for a previously placed section agrees with the
image, even with duplicate names, mixed old and new sections or prior claims. -/
theorem definitions_sound (claimed : Name → Bool) (xs : List (Symbol Name)) :
    Sound i (definitionsOf i claimed xs) := by
  have loop (ys : List (Symbol Name)) (s : State Name) (h : Sound i s) :
      Sound i (ys.foldl (step i) s) := by
    induction ys generalizing s with
    | nil => exact h
    | cons x ys ih => exact ih _ (preserves i s h x)
  exact loop xs _ (by simp [Sound])

/-- Without a jump the address must be the global itself. In particular,
a collected winner missing from the globals cannot license a weak copy. -/
theorem direct (claimed : Name → Bool) (xs : List (Symbol Name)) {n p base}
    (found : (definitionsOf i claimed xs).defined n = some p)
    (old : i.present p.section = some base) (plain : i.jumps n = none) :
    i.globals n = some (base + p.value) := by
  simpa [Has, plain] using definitions_sound i claimed xs n p base found old

/-- A matching entry for an unclaimed name is actually supplied. -/
theorem accepted (s : State Name) (x : Symbol Name) {base}
    (free : s.claimed x.name = false) (old : i.present x.atSection.section = some base)
    (hit : Has i x.name (base + x.atSection.value)) :
    (step i s x).defined x.name = some x.atSection ∧ (step i s x).claimed x.name = true := by
  simp [step, action, old, own_iff, hit, free]

private def sample (base : UInt64) (global : Option UInt64) (jump : Option (UInt64 × UInt64))
    (prior : Bool) : State String :=
  let image : Image String :=
    ⟨fun k => if k = 2 then some base else none,
     fun n => if n = ".symtab" then global else none,
     fun n => if n = ".symtab" then jump else some (200, 104)⟩
  definitionsOf image (fun n => prior && n == ".symtab")
    [{ name := ".symtab", atSection := ⟨2, 4⟩ }, { name := ".symtab", atSection := ⟨2, 8⟩ }]

-- A losing copy followed by the winner, and a moved function.
example : (sample 100 (some 108) none false).defined ".symtab" = some ⟨2, 8⟩ := by decide
example : (sample 100 (some 200) (some (200, 104)) false).defined ".symtab" = some ⟨2, 4⟩ := by decide
-- A different entry point, wrong destination, or absent global cannot license a call.
example : (sample 100 (some 200) (some (201, 104)) false).defined ".symtab" = none := by decide
example : (sample 100 (some 200) (some (200, 105)) false).claimed ".symtab" = false := by decide
example : (sample 100 none (some (200, 104)) false).defined ".symtab" = none := by decide

private def showOption {α : Type} [ToString α] : Option α → String
  | none => "None"
  | some v => s!"Some({v})"

end PresentDefinitions

/-- info: 'PresentDefinitions.definitions_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitions.definitions_sound
/-- info: 'PresentDefinitions.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitions.direct
/-- info: 'PresentDefinitions.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitions.accepted
/-- info: 'PresentDefinitions.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PresentDefinitions.rejected

open PresentDefinitions in
def main : IO Unit := do
  for base in [100, (0 : UInt64) - 4] do
    for global in [none, some 104, some 108, some 200, some 0] do
      for jump in [none, some (200, 104), some (200, 108), some (201, 104), some (200, 105)] do
        for prior in [false, true] do
          let s := sample base global jump prior
          let value := ((s.defined ".symtab").map (·.value)).getD 0
          IO.println s!"present {base} {showOption global} {showOption jump} {prior} {value} {s.claimed ".symtab"}"
