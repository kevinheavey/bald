import DriverWriteJoinSlices
import DriverLoadPairExamples
import LinkReferenceElf

/-! A fixed-address ELF64 queue. Copy both text contributions and both data
contributions before patching the caller. The table writer keeps a symtab
and strtab of its own, so the comparison with the GNU pair concerns loaded
bytes and entry, independently of the reference writer's directory. -/
namespace DriverWriteJoin
open SystemLink.Stages LinkReference DriverReplayTail DriverJobPair LinkRoutes

open LinkReference.Equivalence.DriverPositiveExample.PC.LoadPair (result laid)

private def pack (n : Nat) (cells : List Cell) := (Cell.pack n cells).getD ByteArray.empty

def tables : DriverWriters.Separation.Tail where
  symbols := pack 72 (symbolRow 1 24 ⟨LinkReserved.ascii "_start",16,1,0x401000,0,0⟩ ++
    symbolRow 8 48 ⟨LinkReserved.ascii "f",16,1,0x401008,0,0⟩)
  strings := "\x00_start\x00f\x00".toUTF8
  names := "\x00.text\x00.data\x00.symtab\x00.strtab\x00.shstrtab\x00".toUTF8
  sections := zeros 64 ++
    pack 64 (sectionCells 0 1 1 6 0x401000 4096 9 0 0 1 0) ++
    pack 64 (sectionCells 0 7 1 3 0x402000 8192 2 0 0 1 0) ++
    pack 64 (sectionCells 0 13 2 0 0 8200 72 4 1 8 24) ++
    pack 64 (sectionCells 0 21 3 0 0 8272 10 0 0 1 0) ++
    pack 64 (sectionCells 0 29 3 0 0 8282 39 0 0 1 0)

def copies : DriverWriters.Pieces :=
  [(4096,⟨#[72,141,5,0,0,0,0,195]⟩),(4104,⟨#[195]⟩),(8192,⟨#[5]⟩),(8193,⟨#[6]⟩)]

def patch : Nat × ByteArray := (4099,⟨#[1,0,0,0]⟩)

noncomputable def file : Static where
  plan := ⟨result.rooms,result.image,fun _ _ => .inputs,8200,8712⟩
  unloaded := 0
  tail := tables
  inputs := copies ++ [patch]
  frames := []
  notes := []
  elf := pack 64 (elfHeader 0 0x401000 4 8328 6)
  phdr := result.image.headers.foldl (fun b (s,flags,align) =>
    b ++ pack 56 (programCells 0 (Program.linear s flags align))) ByteArray.empty

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem checked : file.Checked := by
  obtain ⟨_,_,_,mapped,_,_,files,_,_,_,_,_,_,_,paged,_⟩ := LayoutImage.Good.part laid.image
  refine ⟨⟨mapped,paged,by decide⟩,files,by kernel_rfl,by kernel_rfl,?_,?_,?_,
    by kernel_rfl,by kernel_rfl,by decide +kernel,by decide⟩
  · intro q m
    change q ∈ copies ++ [patch] at m
    simp only [copies,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with (rfl | rfl | rfl | rfl) | rfl
    · exact .inl ⟨result.rooms[0]!,result.image.places[0]!,List.mem_cons_self,rfl,rfl,
        by decide,by decide⟩
    · exact .inl ⟨result.rooms[3]!,result.image.places[3]!,
        .tail _ (.tail _ List.mem_cons_self),rfl,rfl,by decide,by decide⟩
    · exact .inl ⟨result.rooms[1]!,result.image.places[1]!,
        .tail _ List.mem_cons_self,rfl,rfl,by decide,by decide⟩
    · exact .inl ⟨result.rooms[4]!,result.image.places[4]!,
        .tail _ (.tail _ (.tail _ List.mem_cons_self)),rfl,rfl,by decide,by decide⟩
    · exact .inl ⟨result.rooms[0]!,result.image.places[0]!,List.mem_cons_self,rfl,rfl,
        by decide,by decide⟩
  all_goals intro q m; contradiction

theorem mapped : DriverFreshZeros.mapped 12288 file.plan.size [0,4096,8192,12287] =
    some (zeros 8712) :=
  DriverFreshZeros.mapped_eq (by decide) (by simp)

/-- The two returning jobs can yield at any byte of the input writer. -/
theorem run (k : Nat) :
    Threads (schedule file k) ∧
    schedule file k 8712 file.queue = DriverJobJoin.visible (zeros 8712) (events file k) ∧
    file.Result (zeros 8712) (events file k) :=
  replay file k checked mapped

noncomputable def output (k : Nat) := schedule file k 8712 file.queue

theorem serial (k : Nat) : output k = file.serial.foldl write (zeros 8712) :=
  (run k).2.1.trans (run k).2.2.replay.written

#print axioms checked
#print axioms run
#print axioms serial
end DriverWriteJoin
