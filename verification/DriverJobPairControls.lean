import DriverJobPair
import DriverReplayTailControls
import LinkReferenceElf

namespace DriverJobPair.Controls
open DriverJobJoin LinkRoutes DriverReplayTail DriverExtent.Examples
open DriverReplayTail.Controls (sample checked)

-- Use the checked tail geometry with a fixed-address ELF64 x86-64 front
-- and a loaded .text piece. The tail is still a layout fixture.
def code : ByteArray := ⟨#[0x31,0xff,0x6a,0x3c,0x58,0x0f,0x05,0x90]⟩

def file : Static := {sample with
  inputs := [(120,code)]
  elf := (LinkReference.Cell.pack 64
    (LinkReference.elfHeader 0 0x400078 1 176 1)).getD ⟨#[]⟩
  phdr := (LinkReference.Cell.pack 56 (LinkReference.programCells 0
    ⟨⟨1,0,0x400000,136,144⟩,5,4096,0x400000⟩)).getD ⟨#[]⟩}

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem validFile : file.Checked := by
  refine ⟨checked.layout,checked.files,checked.split,checked.extent,?_,checked.frames,
    checked.notes,by decide,by decide,checked.symbols,checked.strings⟩
  intro q m
  have eq : q = (120,code) := List.mem_singleton.mp m
  subst q
  exact .inl ⟨text,⟨0x400078,120,8⟩,List.mem_cons_self,rfl,rfl,by decide,by decide⟩

-- Job 4 and job 0 both resume. Return tokens consume no dispatch slots.
theorem switches : indices (events file 2) =
    List.replicate 64 4 ++ [0,0] ++ List.replicate 56 4 ++
      List.replicate 6 0 ++ List.replicate 96 3 := by decide

theorem interleaved : Mixed file.queue (stores (events file 2)) :=
  DriverJobPair.mixed file 2

theorem executed : Threads (schedule file 2) ∧
    schedule file 2 240 file.queue = visible (zeros 240) (events file 2) ∧
    file.Result (zeros 240) (events file 2) :=
  replay file 2 validFile (DriverFreshZeros.mapped_eq (capacity := 256)
    (touches := [0,120,239,255]) (by decide) (by simp))

theorem tailBytes : (schedule file 2 240 file.queue).extract 168 172 = ⟨#[0,102,111,0]⟩ := by
  rw [executed.2.1]
  exact executed.2.2.slices (168,file.tail.strings) (.tail _ List.mem_cons_self)

theorem frontAndText : (schedule file 2 240 file.queue).extract 0 128 =
    file.elf ++ file.phdr ++ code := by
  rw [executed.2.1,executed.2.2.replay.written]
  decide

-- Swap only the first two .text stores, leaving all return tokens intact.
def swapped : List Event :=
  let es := events file 2
  es.take 64 ++ (es.drop 64 |>.take 2).reverse ++ es.drop 66

theorem rejected : joined (jobs file.queue) swapped = false := by decide

#print axioms switches
#print axioms interleaved
#print axioms executed
#print axioms tailBytes
#print axioms frontAndText
#print axioms rejected
end DriverJobPair.Controls
