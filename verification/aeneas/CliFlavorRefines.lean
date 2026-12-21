import CliFlavor
import CliSlotRefines

/-! A selector is recognized only at the front, before response expansion.
Its *value* folds ASCII case. The flag and the restricted program names
are exact. Isolated targets take precedence and consume no arguments. -/
open Aeneas Aeneas.Std Result bald_response bald_response.bald_env.isolated CliText
open CliSlot (foldCase eqFold)
namespace CliLeading

attribute [local implicit_reducible] Str
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def names : List (Str × Str) :=
  [(toStr "gnu", toStr "ld.lld"), (toStr "ld", toStr "ld.lld"), (toStr "ld.lld", toStr "ld.lld"),
   (toStr "ld.bfd", toStr "ld.bfd"), (toStr "link", toStr "lld-link"), (toStr "lld-link", toStr "lld-link"),
   (toStr "darwin", toStr "ld64.lld"), (toStr "ld64", toStr "ld64.lld"), (toStr "ld64.lld", toStr "ld64.lld"),
   (toStr "wasm", toStr "wasm-ld"), (toStr "ld-wasm", toStr "wasm-ld"), (toStr "wasm-ld", toStr "wasm-ld")]

def lookup (s : Str) : List (Str × Str) → Option Str
  | [] => none
  | (key, program) :: rest =>
    if foldCase (bytes s) = foldCase (bytes key) then some program else lookup s rest

private theorem distribute {α : Type} {p : Prop} [Decidable p] (a b : α) :
    (if p then ok a else ok b) = ok (if p then a else b) := by split <;> rfl

theorem canonical (s : Str) : flavor_program s = ok (lookup s names) := by
  simp only [flavor_program, flavor_program.closure.Insts.CoreOpsFunctionFnTupleShared2StrBool.call,
    eqFold, bind_ok, decide_eq_true_eq, names, lookup, distribute]

def permitted (exe program : Str) : Bool :=
  if exe = toStr "bald-elf" then decide (program ∈ [toStr "ld.lld", toStr "ld.bfd"])
  else if exe = toStr "bald-macho" then decide (program = toStr "ld64.lld")
  else if exe = toStr "bald-pe" then decide (program ∈ [toStr "ld.lld", toStr "ld.bfd", toStr "lld-link"])
  else if exe ∈ [toStr "bald-wasm", toStr "bald-wasm-lto"] then decide (program = toStr "wasm-ld")
  else true

theorem allowed (exe program : Str) :
    flavor_allowed exe program = ok (permitted exe program) := by
  simp only [flavor_allowed, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq, distribute,
    permitted, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs <;> simp_all

def forced : Target → Str
  | .Elf => toStr "ld.lld"
  | .Macho => toStr "ld64.lld"
  | .Coff => toStr "lld-link"
  | .Wasm => toStr "wasm-ld"

theorem driver (t : Target) : t.driver = ok (forced t) := by cases t <;> rfl

def selector (s : Str) : Bool := decide (s ∈ [toStr "--flavor", toStr "-flavor"])

def expected (exe : Str) (target : Option Target) (flag : Str) (value : Option Str) : Leading :=
  match target with
  | some t => if permitted exe (forced t) then .Select (forced t) false else .Forbidden none
  | none =>
    if selector flag then
      match value with
      | none => .Missing
      | some n =>
        match lookup n names with
        | none => .Unknown n
        | some p => if permitted exe p then .Select p true else .Forbidden (some n)
    else .Keep

theorem select (exe : Str) (target : Option Target) (flag : Str) (value : Option Str) :
    leading_flavor exe target flag value = ok (expected exe target flag value) := by
  cases target with
  | some t =>
    simp [leading_flavor, driver, allowed, expected, core.option.Option.is_some, distribute]
  | none =>
    simp only [leading_flavor, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq,
      distribute, expected, selector, List.mem_cons, List.not_mem_nil, or_false]
    cases value with
    | none => split_ifs <;> simp_all
    | some n =>
      cases h : lookup n names <;>
        simp [canonical, h, allowed, core.option.Option.is_some, distribute]

/-- First and second words passed by the response loader. -/
def first (exe : Str) (target : Option Target) (xs : List Str) :=
  leading_flavor exe target (xs.head?.getD (toStr "")) xs[1]?

/-- Exactly the two words of a permitted explicit selector can be
removed. Extending the argument list after that pair has no effect. -/
theorem consumes (exe p : Str) (target : Option Target) (xs : List Str) :
    first exe target xs = ok (.Select p true) ↔
      target = none ∧ ∃ flag n rest, xs = flag :: n :: rest ∧ selector flag ∧
        lookup n names = some p ∧ permitted exe p := by
  rw [first, select]
  cases target with
  | some t => simp [expected]; split <;> simp
  | none =>
    match xs with
    | [] =>
      have empty : selector (toStr "") = false := by decide +kernel
      simp [expected, empty]
    | [w] => cases h : selector w <;> simp [expected, h]
    | w :: n :: rest =>
      cases h : selector w <;> cases k : lookup n names <;> simp [expected, h, k]
      split <;> simp_all <;> rintro rfl <;> assumption

/-- An isolated target wins even over a leading, malformed selector. -/
theorem isolated (exe : Str) (t : Target) (xs : List Str) :
    first exe (some t) xs =
      ok (if permitted exe (forced t) then .Select (forced t) false else .Forbidden none) := by
  rw [first, select]; rfl

end CliLeading
