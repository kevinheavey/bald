import ElfMode
import CliHeadRefines

/-! Dispatch of canonical separate options. The syntax selects mandatory
thread counts. The semantics independently select the empty-output rule. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator IteratorStream
open bald_args_parse_a.bald_args_state.operand

namespace CliOperand

inductive Slot
  | out | entry | dir | lib | threads

inductive Need
  | pass | bare | value (slot : Slot)

def need (w : Str) (llvm ld64 : Bool) : Need :=
  if w = toStr "-o" ∨ w = toStr "--output" then .value .out
  else if w = toStr "-e" ∨ w = toStr "--entry" then .value .entry
  else if w = toStr "-L" ∨ w = toStr "--library-path" then .value .dir
  else if w = toStr "-l" ∧ ld64 then .bare
  else if w = toStr "-l" ∨ w = toStr "--library" then .value .lib
  else if w = toStr "--threads" ∧ llvm then .value .threads
  else .pass

def flag : Slot → Str
  | .out => toStr "-o"
  | .entry => toStr "-e"
  | .dir => toStr "-L"
  | .lib => toStr "-l"
  | .threads => toStr "--threads"

def supply (lld : Bool) (slot : Slot) (w : Str) : Operand :=
  match slot with
  | .out => if lld ∧ w = toStr "" then .Output (toStr "a.out") false else .Output w true
  | .entry => .Entry w
  | .dir => .Directory w
  | .lib => .Library w
  | .threads => .Threads w

variable {I : Type} (it : Iterator I Str)

def consume (lld : Bool) (i : I) : Need → Result (Option Operand × I)
  | .pass => ok (none, i)
  | .bare => ok (some (.Library (toStr "")), i)
  | .value slot => do
    let (w, j) ← it.next i
    let action := match w with
      | some x => supply lld slot x
      | none => .Missing (flag slot)
    ok (some action, j)

set_option maxHeartbeats 2000000 in
theorem decision (w : Str) (i : I) (llvm lld ld64 : Bool) :
    Operand.take it w i llvm lld ld64 = consume it lld i (need w llvm ld64) := by
  simp only [Operand.take, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq, need]
  split_ifs <;> simp_all [consume, flag, supply]
  all_goals
    congr 1
    funext pair
    rcases pair with ⟨_ | x, j⟩
    · rfl
    · by_cases empty : x = toStr "" <;> simp [*]

theorem separate (w : Str) (i : I) (llvm lld ld64 : Bool) (slot : Slot) (x : Str) (xs : List Str)
    (required : need w llvm ld64 = .value slot) (input : Reads it.next i (x :: xs)) :
    ∃ j, Operand.take it w i llvm lld ld64 = ok (some (supply lld slot x), j) ∧
      Reads it.next j xs := by
  cases input with
  | @cons _ j _ _ step rest => exact ⟨j, by simp [decision, required, consume, step], rest⟩

theorem missing (w : Str) (i : I) (llvm lld ld64 : Bool) (slot : Slot)
    (required : need w llvm ld64 = .value slot) (input : Reads it.next i []) :
    ∃ j, Operand.take it w i llvm lld ld64 = ok (some (.Missing (flag slot)), j) := by
  cases input with
  | @nil _ j stop => exact ⟨j, by simp [decision, required, consume, stop]⟩

end CliOperand
