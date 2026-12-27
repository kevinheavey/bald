import DriverGlobalsViewRequest
import DriverGlobalsViewCases
import HeaderHandoverCases
import DriverStaticRowsControls

/-! Two ordered records on an x86-64 GNU tail. Vary only the stored
local prefix and the strip flag. Unrelated layout fields are unused. -/
namespace DriverGlobalsView.Controls
open Aeneas Aeneas.Std Result DriverGlobalsViewCases
open DriverStaticRows.Controls (pair)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def value (all : Bool) := store rows (if all then 2#usize else 1#usize)
  (by cases all <;> simp [rows,alloc.vec.Vec.val,Slice.from_val])

private def base (all : Bool) : @HeaderHandover.Layout (WithGlobals Unit) (layout Unit) := by
  let inst := layout Unit
  repeat' first
    | exact value all
    | exact bald_output_header_layout.bald_elf_types.Arch.X86_64
    | exact ()
    | exact false
    | exact none
    | exact []
    | exact alloc.vec.Vec.new _
    | exact 0#u64
    | exact 0#u32
    | exact 0#u16
    | exact 0#u8
    | exact 0#usize
    | constructor!

private def read := view (δ := Unit) 1024 (by decide)

private def exampleRequest (all strip : Bool) :=
  @DriverHeaderTail.requestFrom (WithGlobals Unit) (layout Unit) (base all) pair read strip

theorem changed :
    (exampleRequest false false).first = 2 ∧
    (exampleRequest true false).first = 3 ∧
    (exampleRequest false false).symbols = 3 ∧
    (exampleRequest true false).symbols = 3 ∧
    (exampleRequest true true).first = 0 ∧
    (exampleRequest true true).symbols = 0 := by
  have count (all : Bool) : (exampleRequest all false).globals = 2 := by
    refine (request (base all) pair false 1024 (by decide)).1.trans ?_
    change (mapped symbol rows).val.length = 2
    rw [mapped_val,List.length_map]
    simp [rows,alloc.vec.Vec.val,Slice.from_val]
  refine ⟨rfl,rfl,?_,?_,rfl,rfl⟩
  · unfold DriverProductionExtent.Request.symbols
    rw [count]
    rfl
  · unfold DriverProductionExtent.Request.symbols
    rw [count]
    rfl

#guard GlobalsPrefix
#guard GlobalsCount == some 1
#guard (view (δ := Unit) 1 (by decide) (value false)).chunks.map DriverHeaderTail.nameBytes == [2,2]
#guard ((read (value false)).chunks.flatten.map fun s => s.2.val.map UScalar.val) == [[97],[102]]
#guard (exampleRequest false false).globalNames == [4]

#print axioms changed
end DriverGlobalsView.Controls
