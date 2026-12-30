import PeDirectories
import PeSections
import PeLinkShown

/-! `regions_read` and `directory_read` for the program of `PeLinkShown`, with the plan that Bald had for it. `#guard` runs the writer.
-/
open Aeneas Aeneas.Std Result bald_pe_write_headers PeHeaderStage
open HeaderEncode HeaderWrites HeaderParts
open PeLink PeLink.Meaning
namespace PeHeadersExample
set_option maxRecDepth 100000

def part (title : List Std.U8) (small : title.length ≤ Std.Usize.max) (chars : Std.U32) (size rva at_ : Std.U64) : bald_pe_write_plan.OutSec :=
  { number := none, «name» := ⟨.from title small⟩, chars, align := 16#u64, size, rva, file_off := at_, has_raw := true, initialized_size := none }

def inputs : HeaderInputs :=
  { plan { image with fixed := true, dynamic_base := false } with
    output_sections := .from [part [46#u8,116#u8,101#u8,120#u8,116#u8] (by simp; scalar_tac) 0x60000020#u32 11#u64 4096#u64 1024#u64,
      part [46#u8,114#u8,100#u8,97#u8,116#u8,97#u8] (by simp; scalar_tac) 0x40000040#u32 8#u64 8192#u64 1536#u64,
      part [46#u8,112#u8,100#u8,97#u8,116#u8,97#u8] (by simp; scalar_tac) 0x40000040#u32 12#u64 12288#u64 2048#u64] (by simp; scalar_tac)
    section_order := .from [0#u32,1#u32,2#u32] (by simp; scalar_tac), statement_only := .from [false,false,false] (by simp; scalar_tac)
    text_section := some 0#u32, entry_rva := 4096#u64, image_end := 16384#u64, headers_size := 1024#u64
    exception_dir := Array.make 2#usize [12288#u64,12#u64] }

def blank : Slice Std.U8 := .from (List.replicate 2560 0#u8) (by rw [List.length_replicate]; scalar_tac)

/-- The headers of the file, and nothing behind them yet. -/
def headers : List Std.U8 := (Shown.bytes.take 1024).map (fun b => ⟨b.toBitVec⟩) ++ List.replicate 1536 0#u8
def written : Slice Std.U8 := .from headers (by rw [show headers.length = 2560 by decide +kernel]; scalar_tac)

#guard match (write_headers_inner blank inputs).match with
  | .ok (.Ok (),file) => file.val == headers
  | _ => false

private theorem start : table inputs (offset inputs.dos_stub inputs.options.gnu_ld) = 384 := by simp [table,tail,offset,inputs,plan,image,narrow_image]

private theorem finished : Finished inputs written Shown.file := by
  have all : ∀ p < 504, Relr.Elf.bytes Shown.file p = ((headers[p]?).map (·.val)).getD 0 := by decide +kernel
  intro p lt _
  rw [show written.val = headers from Slice.from_val ..]
  refine all p (Nat.lt_of_lt_of_eq lt ?_)
  rw [start]; simp [inputs]

private theorem no_stub : Program inputs.dos_stub := fun _ h => by cases h

/-- Windows reads three sections, and the directory of the exception rows as Bald has it. -/
theorem read_back (run : write_headers_inner blank inputs = ok (.Ok (),written)) :
    Shown.output.view.regions.size = 3 ∧ Shown.output.view.directory 3 = (12288,12) := by
  obtain ⟨many,_⟩ := PeSections.regions_read no_stub run finished Shown.formed
  have each := PeDirectories.directory_read no_stub run finished Shown.formed rfl (fun p _ lt => by
    rw [show blank.val = List.replicate 2560 0#u8 from Slice.from_val ..,List.getElem?_replicate,ite_eq_left]
    exact Nat.lt_trans lt (by rw [start]; decide)) 3 (by decide)
  refine ⟨by simpa [inputs] using many,?_⟩
  simpa [PeDirectories.handed,word,inputs,Array.make] using each

#print axioms read_back
end PeHeadersExample
