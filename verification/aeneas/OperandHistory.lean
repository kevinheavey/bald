import OperandSlots

/-! Last assignment wins per option. Locking growth is independent
of the four strings, including an explicitly written maximum of zero. -/
open Aeneas Aeneas.Std Result limits limits.args
namespace Wasm.Operands

def empty : Words := ⟨none, none, none, none⟩

theorem fresh_eq : fresh = ok (requests empty false) := by
  simp only [fresh, Requests.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default,
    core.option.Option.Insts.CoreDefaultDefault.default, core.default.DefaultBool.default,
    Bind.bind, bind_ok, requests, empty]
  congr 2

inductive Edit where
  | assign (k : Operand) (s : Str)
  | fixMaximum

def run : List Edit → Requests → Result Requests
  | [], r => ok r
  | .assign k s :: rest, r => Requests.set r k s >>= run rest
  | .fixMaximum :: rest, r => Requests.fix_maximum r >>= run rest

def selected (k : Operand) : Edit → Option Str
  | .assign field s =>
    match k, field with
    | .InitialHeap, .InitialHeap | .InitialMemory, .InitialMemory
    | .MaxMemory, .MaxMemory | .PageSize, .PageSize => some s
    | _, _ => none
  | .fixMaximum => none

def last (xs : List Edit) (k : Operand) : Option Str :=
  xs.reverse.findSome? (selected k)

def locked (xs : List Edit) : Bool :=
  xs.any fun e => match e with
    | .fixMaximum => true
    | .assign _ _ => false

theorem history (xs : List Edit) (w : Words) (fixed : Bool) :
    ∃ u : Words, run xs (requests w fixed) = ok (requests u (fixed || locked xs)) ∧
      ∀ k, u.read k = (last xs k).or (w.read k) := by
  induction xs generalizing w fixed with
  | nil =>
    refine ⟨w, ?_, ?_⟩
    · simp [run, locked]
    · intro k; rfl
  | cons e xs ih =>
    cases e with
    | assign i s =>
      obtain ⟨u, step, atSlot⟩ := ih (w.put i (some s)) fixed
      refine ⟨u, ?_, ?_⟩
      · simpa [run, set, locked] using step
      · intro k
        rw [atSlot]
        unfold last
        rw [List.reverse_cons, List.findSome?_append]
        cases xs.reverse.findSome? (selected k) with
        | some _ => rfl
        | none => cases k <;> cases i <;> rfl
    | fixMaximum =>
      obtain ⟨u, step, atSlot⟩ := ih w true
      refine ⟨u, ?_, ?_⟩
      · simpa [run, lock, locked] using step
      · intro k
        rw [atSlot]
        unfold last
        rw [List.reverse_cons, List.findSome?_append]
        cases xs.reverse.findSome? (selected k) <;> rfl

#print axioms fresh_eq
#print axioms history

end Wasm.Operands
