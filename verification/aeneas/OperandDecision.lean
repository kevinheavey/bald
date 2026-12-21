import OperandNumber

/-! Values used by the layout checker. Both explicit zero and a
malformed maximum suppress the conflict with fixed memory. A malformed
page generates both a number error and a page-size error. -/
open Aeneas Aeneas.Std Result limits limits.args core.num.nonzero
namespace Wasm.Operands

abbrev Positive := NonZero Std.U64 core.num.niche_types.NonZeroU64Inner

def positive (x : Std.U64) : Option Positive :=
  if h : x.val = 0 then none else some ⟨⟨x, h⟩⟩

def pageSize (x : Std.U64) : Option PageSize :=
  if x.val = 1 then some .Byte
  else if x.val = 65536 then some .Standard
  else none

def maximum (fixed : Bool) : Option Positive → Option Maximum
  | some n => if fixed then none else some (.Bytes n)
  | none => some (if fixed then .Fixed else .Automatic)

def failed (fs : Fields Bool) : Bool :=
  fs.heap || fs.initial || fs.maximum || fs.page

def format (w : Words) := pageSize (numeric 65536#u64 w.page)
def cap (w : Words) (fixed : Bool) := maximum fixed (positive (numeric 0#u64 w.maximum))

def errors (w : Words) (fixed : Bool) : Errors :=
  ⟨requests w fixed, (flags w).row, (format w).isNone, (cap w fixed).isNone⟩

def config (w : Words) (page : PageSize) (m : Maximum) : MemoryConfig :=
  ⟨page, numeric 0#u64 w.heap, positive (numeric 0#u64 w.initial), m⟩

def decision (w : Words) (fixed : Bool) : core.result.Result MemoryConfig Errors :=
  if failed (flags w) then .Err (errors w fixed)
  else match format w, cap w fixed with
    | some p, some m => .Ok (config w p m)
    | _, _ => .Err (errors w fixed)

theorem nonzero (x : Std.U64) :
    NonZero.new ZeroablePrimitiveU64 x = ok (positive x) := by
  by_cases h : x.val = 0 <;> simp [positive, h]

theorem marked (fs : Fields Bool) :
    core.slice.Slice.contains core.cmp.PartialEqBool (Array.to_slice fs.row) true =
      ok (failed fs) := by
  obtain ⟨a, b, c, d⟩ := fs
  simp only [core.slice.Slice.contains, Array.to_slice, Slice.from_val, Fields.row, Array.make_val]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [List.anyM, core.cmp.impls.PartialEqBool.eq, failed] <;> rfl

theorem pages (x : Std.U64) :
    (match x with
    | 1#uscalar => ok (some PageSize.Byte)
    | 65536#uscalar => ok (some PageSize.Standard)
    | _ => ok none) = ok (pageSize x) := by
  split
  · rfl
  · rfl
  · rename_i h₁ h₂
    have one : x.val ≠ 1 := fun h => h₁ (UScalar.eq_of_val_eq h)
    have big : x.val ≠ 65536 := fun h => h₂ (UScalar.eq_of_val_eq h)
    simp [pageSize, one, big]

#print axioms nonzero
#print axioms marked
#print axioms pages

end Wasm.Operands
