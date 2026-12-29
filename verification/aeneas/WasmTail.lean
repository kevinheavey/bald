import WasmExportAll
import WasmGlobalsOwn
import WasmSections
import WasmLinkFrames

/-! The sections that `bald_wasm_image_sections` appends, as the Lean linker's codecs write them. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList
open WasmLink.Tables (Frame globalSection exportSection)
namespace WasmTail
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A section, unless it would be empty. -/
def unless (none : Bool) (id : UInt8) (contents : ByteArray) : List Frame := if none then [] else [.plain id contents]

def bytesOf (fs : List Frame) : ByteArray := CoreLink.putAll Frame.bytes fs

/-- The globals of a module, as the claim reads them. -/
def moduleGlobals (gs : List Global) : Array WasmLink.Global := (gs.map fun g => ⟨WasmValues.global g.1,bytes g.2.val⟩).toArray

def moduleExports (rows : List Row) : Array WasmLink.Export := (rows.map fun r => ⟨r.1,WasmSections.space r.2.1,r.2.2.val⟩).toArray

theorem write_globals_exact {gs : Slice Global} {out p out' p' : alloc.vec.Vec Std.U8} (run : write_globals gs out p = ok (out',p'))
    (packed : ∀ g ∈ gs.val, WasmValues.Packed g.1) (few : gs.val.length < 2^32)
    (small : (globalSection.put (moduleGlobals gs.val)).size < 2^32)
    (room : out.val.length + (globalSection.put (moduleGlobals gs.val)).size + 6 ≤ Std.Usize.max) :
    bytes out'.val = bytes out.val ++ bytesOf (unless gs.val.isEmpty 6 (globalSection.put (moduleGlobals gs.val))) := by
  unfold write_globals at run
  trace_state
  sorry

end WasmTail
