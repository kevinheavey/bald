import CliSortedLookup
import CliSortedNames
import CliArity.Funs

/-! The specification comes from the text rows. The tables, names
and offsets come from the Rust build. The kernel checks the boundary,
strict order and contents of each generated table. -/
open Aeneas Aeneas.Std Result CliWidths CliText
namespace CliSorted

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def unpack (s : Str) (rows : Slice Row) :=
  rows.val.map fun r => (label s r, r.2.2)

theorem nativeTable : good NATIVE_NAMES NATIVE ∧ unpack NATIVE_NAMES NATIVE = Declared.native := by
  unfold NATIVE_NAMES NATIVE toStrChunks Declared.native
  decide +kernel

theorem peTable : good PE_NAMES PE_OPTIONS ∧ unpack PE_NAMES PE_OPTIONS = Declared.pe := by
  unfold PE_NAMES PE_OPTIONS toStrChunks Declared.pe
  decide +kernel

theorem nativeGood : good NATIVE_NAMES NATIVE := nativeTable.1
theorem peGood : good PE_NAMES PE_OPTIONS := peTable.1

theorem listed {s : Str} {rows : Slice Row} (h : good s rows) (k : Str) (b : Bool) :
    lookup s rows k = some b ↔ (bytes k, b) ∈ unpack s rows := by
  rw [lookup_iff h]
  simp [unpack]

theorem nativeBit (k : Str) (b : Bool) :
    lookup NATIVE_NAMES NATIVE k = some b ↔ (bytes k, b) ∈ Declared.native := by
  rw [listed nativeGood, nativeTable.2]

theorem peBit (k : Str) (b : Bool) :
    lookup PE_NAMES PE_OPTIONS k = some b ↔ (bytes k, b) ∈ Declared.pe := by
  rw [listed peGood, peTable.2]

end CliSorted
