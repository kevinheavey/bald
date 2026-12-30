import MachoRpath
import MachoSegmentCommand
import MachoCommandCases

/-! A run path and a segment with two sections, whose commands Bald and the reference both write. -/
open Aeneas Aeneas.Std Result
open bald_macho_commands
open MachoOctets (octets)
open MachoWriteAt (At)
open MachoCommandCases
namespace MachoRecordExample

/-- `@loader_path/../Frameworks`, and its command goes behind 8 bytes of a header of 80. -/
def path : List UInt8 := [64,108,111,97,100,101,114,95,112,97,116,104,47,46,46,47,70,114,97,109,101,119,111,114,107,115]
def text : Slice Std.U8 := few [64#u8,108#u8,111#u8,97#u8,100#u8,101#u8,114#u8,95#u8,112#u8,97#u8,116#u8,104#u8,47#u8,46#u8,46#u8,47#u8,70#u8,114#u8,97#u8,109#u8,101#u8,119#u8,111#u8,114#u8,107#u8,115#u8]
def out : Slice Std.U8 := few (List.replicate 8 255#u8 ++ List.replicate 72 0#u8)

theorem run_path : ∃ out' off', bald_macho_core.put_rpath out 8#usize text = ok (out',off') ∧
    At out' off' (List.replicate 8 255 ++ MachoRpath.command path) (List.replicate 32 0) := by
  obtain ⟨o,f,run,at_⟩ := MachoRpath.rpath_exact (out := out) (n := text) (off := 8#usize) (pre := List.replicate 8 255) (rest := List.replicate 72 0)
    ⟨by decide +kernel,by simp⟩ (by decide +kernel) (by decide +kernel)
  refine ⟨o,f,run,?_⟩
  have same : octets text.val = path := by decide +kernel
  have left : (List.replicate 72 (0 : UInt8)).drop (MachoRpath.padded 12 text.val.length) = List.replicate 32 0 := by decide +kernel
  rwa [same,left] at at_

theorem run_path_reference : MachoLink.Write.namedCommand 0x8000001c [] "@loader_path/../Frameworks" = .ok (MachoRpath.command path) :=
  MachoRpath.rpath_reference _ path (by decide +kernel) (by decide)

/-! `__DATA` with 24 bytes of data, of which the last 8 stay out of the file, and zeros. -/
def label (s : String) : List UInt8 := s.toUTF8.toList ++ List.replicate (16-s.toUTF8.toList.length) 0
def filled : bald_macho_core.OutSec := ⟨"__DATA","__data",0#u32,3#u32,⟨32#u64,8#u64⟩,0x8000#u64,0x4000#u32,false,0#u32,0#u32,vec []⟩
def zeros : bald_macho_core.OutSec := ⟨"__DATA","__bss",1#u32,4#u32,⟨64#u64,0#u64⟩,0x8020#u64,0#u32,true,0#u32,0#u32,vec []⟩
def rows : List MachoSegmentCommand.Row := [(filled,label "__data",label "__DATA"),(zeros,label "__bss",label "__DATA")]
def data : bald_macho_commands.SegmentInputs := ⟨toStr "__DATA",0x8000#u64,0x4000#u64,0x4000#u64,0x4000#u64,3#i32,3#i32,0x10#u32,few [0#u32,1#u32]⟩

theorem segment : MachoLink.Write.segmentRecords ⟨"__DATA",0x8000,0x4000,0x4000,0x4000,3,3,0x10⟩
    [⟨"__data","__DATA",0x8000,24,0x4000,3,0,0,0⟩,⟨"__bss","__DATA",0x8020,64,0,4,1,0,0⟩] =
    .ok (MachoSegmentCommand.command .Arm64 (label "__DATA") data rows) :=
  MachoSegmentCommand.segment_reference _ rfl _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (.cons ⟨by decide +kernel,by decide +kernel,by decide⟩ (.cons ⟨by decide +kernel,by decide +kernel,by decide⟩ .nil))

#print axioms run_path
#print axioms run_path_reference
#print axioms segment
end MachoRecordExample
