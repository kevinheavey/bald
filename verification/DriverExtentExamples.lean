import DriverExtent

/-! A nonempty static layout with a file-backed zero room, BSS beyond
the file, a gap before the tail, and a write to the final byte. -/
namespace DriverExtent.Examples
open SystemLink.Stages LinkRoutes LinkReference.Equivalence

def text : LayoutRoom := {name := ".text", size := 8, align := 8, code := true}
def pad : LayoutRoom := {name := ".pad", size := 8, align := 8, zero := true}
def bss : LayoutRoom := {pad with name := ".bss"}
def rooms := #[text,pad,bss]
def image (finish := 136) (offset := 120) : LayoutImage :=
  ⟨#[⟨0x400078,offset,8⟩,⟨0x400080,900,8⟩,⟨0x400088,901,8⟩],
   [(⟨1,0,0x400000,136,144⟩,5,4096)],finish,0⟩
def setting : Setting := {shared := false, moves := false, page := 4096, relro := false, now := false, stack := none}
def extra : ExtraBytes := ⟨3,16⟩

theorem valid : Checked (image 136) rooms :=
  checked (by decide) (by decide) (q := setting) (by decide) (by decide)

example : (image 136).filed pad ⟨0x400080,900,8⟩ = some (128,8) := by decide
example : (image 136).filed bss ⟨0x400088,901,8⟩ = none := by decide
/-- A memory-only load may start beyond EOF. Giving it a byte in
the file would invalidate the very same layout. -/
def withBss (bytes : Nat) : LayoutImage :=
  {image 136 with headers := (image 136).headers ++ [(⟨1,4096,0x401000,bytes,8⟩,6,4096)]}

example : (withBss 0).paged = true := by decide
example : (withBss 1).paged = false := by decide
example : (image 135).paged = false := by decide
example : (image 136 121).mapped rooms = false := by decide
example : extent (image 136) extra = some 160 := by decide
example : extent (image 136) ⟨0,2^64-137⟩ = some (2^64-1) := by decide
example : extent (image 136) ⟨0,2^64-136⟩ = none := by decide
example : ¬ Fits 160 144 17 := by rw [fits_iff]; decide

def types : Between := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
def program : Program types.types := ⟨(),[],(),fun _ _ => true⟩

def calls (n : Option Nat) : Calls types.types where
  openInputs _ _ := none
  select _ _ _ := some []
  parse _ := some ()
  comdat _ _ := some ()
  globals _ _ := some ()
  edges _ _ := some ()
  winners _ _ _ _ := ()
  bind _ _ _ _ := some ()
  overlaps _ _ _ := false
  markEarly _ _ _ _ _ := ()
  drain _ _ := ()
  finishMarks _ _ _ _ _ := some fun _ _ => true
  collect _ _ _ _ _ := some fun _ _ => true
  collects _ := false
  kept _ _ _ := true
  classify _ _ _ := some ()
  undefined _ _ _ _ := some ()
  bin _ _ _ _ := some ()
  references _ _ _ _ := some ()
  scan _ _ _ _ _ _ := some ()
  place _ _ _ _ _ := some ()
  shape _ _ _ _ _ _ := some ()
  frames _ _ _ _ _ := some ()
  assign _ _ _ _ _ := some ()
  first := ()
  next _ _ _ _ _ := none
  count _ := 0
  sizes _ := []
  sections _ := ()
  extent _ _ _ _ _ := n
  contents _ _ _ _ _ := some ⟨[(120,0x90)],[]⟩
  dynamic _ _ _ _ _ := some []
  unwind _ _ _ _ _ := some []
  tables _ _ _ _ _ := some [(159,1)]
  headers _ _ _ _ _ := some [(0,0x7f)]
  identify _ b := some b

theorem nonempty : ∃ b, (driven (calls (some 160))).write program () ((),()) = some b ∧
    Bounds (image 136) rooms extra b.size :=
  completes valid rfl (by decide) rfl rfl rfl rfl rfl

example : (driven (calls none)).write program () ((),()) = none := rfl

/-- Successful writes alone do not imply containment. -/
example : ((driven (calls (some 159))).write program () ((),())).isSome ∧
    ¬ Fits 159 159 1 := by
  exact ⟨rfl,by rw [fits_iff]; decide⟩

#print axioms nonempty
end DriverExtent.Examples
