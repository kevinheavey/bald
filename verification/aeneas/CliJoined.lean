import CliSpelling

/-! Splitting controls which word the next parser call sees. A spelling
expansion may change the option name. The value must still come from the
original argument. -/

open Aeneas Aeneas.Std Result bald_args_spelling
open core.iter.traits.iterator core.str.pattern CliText
open CliWords.Extracted

namespace CliSpelling

variable {I : Type} (it : Iterator I Str)

def joined (c : ArgumentCursor I) (arg : Str) : Str × ArgumentCursor I :=
  match parts arg with
  | none => (arg,c)
  | some (head, value) =>
    if accepts head c.lld then (head, { c with value := some value }) else (arg,c)

theorem normal (c : ArgumentCursor I) (arg : Str)
    (plain : arg ≠ toStr "-undefined" ∨ c.lld = true) :
    ArgumentCursor.split it c arg = ok (joined c arg) := by
  simp only [ArgumentCursor.split, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq,
    parts_eq, eligible, joined]
  by_cases u : arg = toStr "-undefined"
  · have lld := plain.resolve_left (not_not_intro u)
    simp only [u, lld, ↓reduceIte]
    cases parts (toStr "-undefined") with
    | none => rfl
    | some p => rcases p with ⟨h,v⟩; cases flag : accepts h true <;> simp [flag]
  · simp only [u, ↓reduceIte]
    cases parts arg with
    | none => rfl
    | some p => rcases p with ⟨h,v⟩; cases flag : accepts h c.lld <;> simp [flag]

theorem undefined (i j : I) (v : Option Str) (read : it.next i = ok (v, j)) :
    ArgumentCursor.split it ⟨i, none, false⟩ (toStr "-undefined") =
      ok (match v with
      | none => (toStr "-undefined", ⟨j, none, false⟩)
      | some w => (if w ∈ treatments then toStr "--undefined-treatment" else toStr "--undefined",
          ⟨j, some w, false⟩)) := by
  cases v with
  | none => simp [ArgumentCursor.split, read]
  | some w =>
    simp only [ArgumentCursor.split, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq,
      ↓reduceIte, Bool.false_eq_true, read, treatment]
    by_cases t : w ∈ treatments <;> simp [t]

def expanded (c : ArgumentCursor I) (arg original : Str) : Str × ArgumentCursor I :=
  match parts arg, parts original with
  | some (head,_), some (_,value) =>
    if (bytes head).dropWhile (· == 45#u8) ∈ separateNames.map bytes then
      (head, { c with value := some value })
    else (arg,c)
  | _, _ => (arg,c)

private theorem listed (s : Str) : s ∈ separateNames ↔ bytes s ∈ separateNames.map bytes := by
  simp [List.mem_map]
  constructor
  · intro h; exact ⟨s,h,rfl⟩
  · rintro ⟨t,h,eq⟩; exact (same.mpr eq) ▸ h

theorem fromOriginal (c : ArgumentCursor I) (arg original : Str) :
    ArgumentCursor.split_expanded it c arg original = ok (expanded c arg original) := by
  simp only [ArgumentCursor.split_expanded, parts_eq, bind_ok, expanded]
  cases parts arg with
  | none => rfl
  | some pair =>
    rcases pair with ⟨h,v⟩
    obtain ⟨s, call, key⟩ := trim h '-' 45#u8 (by decide +kernel)
    simp
    simp only [call, bind_ok, arity, takes, Bool.false_and, Bool.not_false, Bool.and_true,
      decide_eq_true_eq, listed s, key]
    cases parts original with
    | none => split <;> rfl
    | some pair =>
      rcases pair with ⟨src, value⟩
      split <;> simp_all

theorem next_value (c : ArgumentCursor I) (arg h v : Str) (eq : parts arg = some (h,v))
    (plain : arg ≠ toStr "-undefined" ∨ c.lld = true) (owns : accepts h c.lld = true) :
    (do
      let (head,d) ← ArgumentCursor.split it c arg
      let (w,e) ← (cursor it).next d
      ok (head,w,e)) = ok (h, some v, { c with value := none }) := by
  rw [normal it c arg plain]
  simp only [joined, eq, owns, ↓reduceIte, bind_ok]
  rcases c with ⟨i, x, lld⟩
  change Aeneas.Std.bind
    (advance it ⟨i,some v,lld⟩) _ = _
  rw [buffered]
  simp

end CliSpelling
