import LoaderIpltExample
import LoaderPackedRead

/-! `.relr.dyn` in the file of `LoaderIpltExample`, from 16 on. The words at 0x4000 and 0x4008 move with the file. They need two words of the table, and it has room for three. -/
open Aeneas Aeneas.Std Result
open bald_output_dyn_relocs
open LinkBytes (bytes)
open LoaderIpltExample (slice)
namespace LoaderPackedExample

def relr : bald_layout_merge_types.OutputSection := { LoaderIpltExample.plt with sh_type := 19#u32, size := 24#u64, addr := 0x210#u64 }
def layout : bald_output_dyn_records.context.RelocationLayout (σ := Unit) := { LoaderIpltExample.layout with outsecs := slice [relr] }
def dynamic : bald_output_dyn_records.context.RelocationInfo (σ := Unit) := { LoaderIpltExample.dynamic with relr_dyn_sec := some 0#u32 }
def out : bald_parallel_write.image.ImageMut := { LoaderIpltExample.out with bytes := { LoaderIpltExample.out.bytes with len := 160#usize } }
def words : Slice Std.U64 := slice [0x4000#u64,3#u64]

/-- **The loader's reader gets both addresses back**, and the bytes around the table stay. -/
theorem both : ∃ out', write_relr out layout dynamic (some words) = ok (.Ok (),out') ∧ (∀ j, j < 16 ∨ 40 ≤ j → out'.bytes.ptr.val[j]? = out.bytes.ptr.val[j]?) ∧
    Relr.readLoaded (Relr.Elf.payload (bytes out'.bytes.ptr.val) (some ⟨0x210,16,24⟩)) = some [0x4000,0x4008] := by
  have long : out.bytes.ptr.val.length = 160 := by rw [show out.bytes.ptr.val = List.replicate 160 0#u8 from Slice.from_val _ _]; rfl
  have are : words.val = [0x4000#u64,3#u64] := Slice.from_val _ _
  exact LoaderPackedRead.in_file (layout := layout) (dynamic := dynamic) (out := out) (table := relr) (ws := words) rfl rfl
    (by rw [show layout.outsecs.val = [relr] from Slice.from_val _ _]; rfl) (by decide) (by decide) (by rw [are]; decide) (by rw [long]; rfl) (by rw [long]; decide)
    (xs := [0x4000,0x4008]) (by rw [are]; decide +kernel) (by decide) (by decide) 0x4008 (by decide) (by decide)

/-- **Without an address**, there is only padding, and the reader finds none. -/
theorem padding : ∃ out', write_relr out layout dynamic (some (slice [])) = ok (.Ok (),out') ∧ (∀ j, j < 16 ∨ 40 ≤ j → out'.bytes.ptr.val[j]? = out.bytes.ptr.val[j]?) ∧
    Relr.readLoaded (Relr.Elf.payload (bytes out'.bytes.ptr.val) (some ⟨0x210,16,24⟩)) = some [] := by
  have long : out.bytes.ptr.val.length = 160 := by rw [show out.bytes.ptr.val = List.replicate 160 0#u8 from Slice.from_val _ _]; rfl
  exact LoaderPackedRead.in_file (layout := layout) (dynamic := dynamic) (out := out) (table := relr) (ws := slice []) rfl rfl
    (by rw [show layout.outsecs.val = [relr] from Slice.from_val _ _]; rfl) (by decide) (by decide) (by decide) (by rw [long]; rfl) (by rw [long]; decide)
    (xs := []) (by rw [show (slice ([] : List Std.U64)).val = [] from Slice.from_val _ _]; rfl) .nil nofun 0 nofun (by decide)

#print axioms both
#print axioms padding
end LoaderPackedExample
