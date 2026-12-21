import CliPrefixNames

/-! Interpret a complete pass independently of Rust's two running candidates.
A successful match returns the first spelling, including on the alias pass.
An empty set and an ambiguous set have distinct outcomes. -/
open Aeneas Aeneas.Std Result CliText CliPrefix
namespace CliAbbrev

attribute [local implicit_reducible] Str
set_option maxHeartbeats 1500000

abbrev Word := Str × Option Std.U16
abbrev Entry := Str × Std.U16
abbrev Candidate := core.result.Result (Option Entry) Unit

def regular (id : Std.U16) := decide (id.val % 2 = 0)

theorem lowBit (id : Std.U16) : id &&& 1#u16 = 0#u16 ↔ regular id = true := by
  rw [UScalar.eq_equiv, UScalar.val_and]
  change (id.val &&& 1) = 0 ↔ _
  simp [regular]

def same (byName : Bool) (x y : Entry) : Bool :=
  if byName then decide (x.1 = y.1) else decide (x.2 = y.2)

def choice (byName : Bool) : List Entry → Candidate
  | [] => .Ok none
  | x :: xs => if xs.all (same byName x) then .Ok (some x) else .Err ()

theorem ambiguous (byName : Bool) (x : Entry) (xs : List Entry) :
    choice byName (x :: xs) = .Err () ↔ ∃ y ∈ xs, same byName x y = false := by
  simp [choice]

theorem unique (byName : Bool) (x : Entry) (xs : List Entry) :
    choice byName (x :: xs) = .Ok (some x) ↔ ∀ y ∈ xs, same byName x y = true := by
  simp [choice]

def vote (byName : Bool) (old : Candidate) (x : Entry) : Candidate :=
  match old with
  | .Ok none => .Ok (some x)
  | .Ok (some y) => if same byName y x then old else .Err ()
  | .Err () => .Err ()

theorem vote_eq (byName : Bool) (xs : List Entry) (x : Entry) :
    vote byName (choice byName xs) x = choice byName (xs ++ [x]) := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    cases prior : ys.all (same byName y) <;> simp [vote, choice, prior]

theorem add_eq (old : Candidate) (full : Str) (id : Std.U16) :
    add core.cmp.PartialEqStr (BuiltinCopy Str) old full id =
      ok (vote (regular id) old (full,id)) := by
  rcases old with (_ | ⟨w, n⟩) | ⟨⟩
  · simp [add, core.result.Result.Insts.CoreOpsTry.branch, vote]
  · simp only [add, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.lift, bind_ok, lowBit, vote, same]
    cases regular id <;> simp [core.str.traits.PartialEqStr.eq]
    all_goals split <;> rfl
  · simp [add, core.result.Result.Insts.CoreOpsTry.branch, vote,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

def visibleWord (key : Str) (target : Target) (w : Word) : Bool :=
  (bytes key).isPrefixOf (bytes w.1) && (w.2.isNone || allowed (owner w.1 owners) target)

def pick (key : Str) (target : Target) (double byName : Bool) (w : Word) : Option Entry :=
  let id := w.2.getD 0#u16
  if visibleWord key target w && (byName || double) && (byName == regular id)
  then some (w.1, id) else none

def pass (key : Str) (target : Target) (double byName : Bool) (ws : List Word) :=
  choice byName (ws.filterMap (pick key target double byName))

theorem extra (key full : Str) (target : Target) (double : Bool) :
    pick key target double true (full,none) =
        (if (bytes key).isPrefixOf (bytes full) then some (full,0#u16) else none) ∧
      pick key target double false (full,none) = none := by
  simp [pick, visibleWord, regular]

theorem single (key : Str) (target : Target) (ws : List Word) :
    pass key target false false ws = .Ok none := by
  have noneSelected : ws.filterMap (pick key target false false) = [] := by
    induction ws <;> simp_all [pick]
  rw [pass, noneSelected, choice]

end CliAbbrev
