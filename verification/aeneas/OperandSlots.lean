import Limits

/-! The four borrowed operands are independent. Keep a named product
as the specification, so the enum discriminants and Rust indexing have
to agree with the actual option names. -/
open Aeneas Aeneas.Std Result limits limits.args
namespace Wasm.Operands

structure Fields (T : Type) where
  heap : T
  initial : T
  maximum : T
  page : T

namespace Fields
variable {T : Type}

def row (a : Fields T) : Array T 4#usize :=
  Array.make _ [a.heap, a.initial, a.maximum, a.page]

def read (a : Fields T) : Operand → T
  | .InitialHeap => a.heap
  | .InitialMemory => a.initial
  | .MaxMemory => a.maximum
  | .PageSize => a.page

def put (a : Fields T) (k : Operand) (v : T) : Fields T :=
  match k with
  | .InitialHeap => {a with heap := v}
  | .InitialMemory => {a with initial := v}
  | .MaxMemory => {a with maximum := v}
  | .PageSize => {a with page := v}

theorem shape (v : Array T 4#usize) : ∃ a : Fields T, v = a.row := by
  have hx : v.val.length = 4 := v.property
  generalize h : v.val = xs at hx
  obtain _ | ⟨a, xs⟩ := xs
  · simp at hx
  obtain _ | ⟨b, xs⟩ := xs
  · simp at hx
  obtain _ | ⟨c, xs⟩ := xs
  · simp at hx
  obtain _ | ⟨d, xs⟩ := xs
  · simp at hx
  cases xs with
  | nil =>
    refine ⟨⟨a, b, c, d⟩, Aeneas.Std.Array.ext _ _ ?_⟩
    simp [row, h]
  | cons => simp at hx

def index (k : Operand) : Std.Usize :=
  IScalar.hcast .Usize (Aeneas.Std.Discriminant.read_discriminant k)

theorem index_val (k : Operand) :
    (index k).val = (⟨0, 1, 2, 3⟩ : Fields Nat).read k := by
  unfold index
  rw [IScalar.hcast_val_eq]
  cases k <;> simp [Aeneas.Std.Discriminant.read_discriminant, Operand.read_discriminant, read]
  all_goals cases System.Platform.numBits_eq <;> simp_all

theorem get (a : Fields T) (k : Operand) :
    Array.index_usize a.row (index k) = ok (a.read k) := by
  simp only [Array.index_usize, Array.getElem?_Usize_eq, row, Array.make_val, index_val]
  cases k <;> rfl

theorem update (a : Fields T) (k : Operand) (v : T) :
    Array.update a.row (index k) v = ok (a.put k v).row := by
  unfold Array.update
  simp only [Array.getElem?_Usize_eq, row, Array.make_val, index_val]
  cases k <;> rfl

end Fields

abbrev Words := Fields (Option Str)

def requests (w : Words) (fixed : Bool) : Requests := ⟨w.row, fixed⟩

theorem stored (w : Words) (fixed : Bool) (k : Operand) :
    Requests.get (requests w fixed) k = ok (w.read k) := by
  simp only [Requests.get, lift, bind_ok]
  exact Fields.get w k

theorem set (w : Words) (fixed : Bool) (k : Operand) (s : Str) :
    Requests.set (requests w fixed) k s = ok (requests (w.put k (some s)) fixed) := by
  simp only [Requests.set, requests, lift, bind_ok, ← Fields.index.eq_def, Fields.update]

theorem lock (w : Words) (fixed : Bool) :
    Requests.fix_maximum (requests w fixed) = ok (requests w true) := rfl

#print axioms Fields.shape
#print axioms Fields.index_val
#print axioms Fields.get
#print axioms Fields.update
#print axioms stored
#print axioms set
#print axioms lock

end Wasm.Operands
