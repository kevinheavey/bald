import MachoDylibCommands
import MachoReadWitness

/-! What `Pods` assumes can hold. -/
open Aeneas Aeneas.Std Result bald_macho_dylib bald_macho_types
open Stub (field)
namespace MachoDylibWitness
open MachoInput MachoReadWitness MachoDylibCommands
set_option maxRecDepth 8192

def id : Record := ⟨DylibCommand,DylibCommand.Insts.BytemuckPodPod,24,fun l c => c.current_version.val = num l 16 4 ∧ c.compatibility_version.val = num l 20 4,fun l _ =>
  ⟨0#u32,0#u32,0#u32,0#u32,scalar l 16,scalar l 20⟩,fun _ _ => ⟨word ..,word ..⟩⟩
def info : Record := ⟨DyldInfoCommand,DyldInfoCommand.Insts.BytemuckPodPod,48,fun l c => c.export_off.val = num l 40 4 ∧ c.export_size.val = num l 44 4,fun l _ =>
  ⟨0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,scalar l 40,scalar l 44⟩,fun _ _ => ⟨word ..,word ..⟩⟩

def all : List Record := [header,command,segment,section_,symtab,row,linked,four,id,info]

theorem apart : Apart all where
  names := by decide
  sizes e m := by
    simp only [all,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · count_fields a,b,c,d,e,f,g,h
    · count_fields a,b
    · count_fields a,b,c,d,e,f,g,h,i,j,k
    · count_fields a,b,c,d,e,f,g,h,i,j,k,l
    · count_fields a,b,c,d,e,f
    · count_fields a,b,c,d,e
    · count_fields a,b,c,d
    · exact ⟨RecordSize.Count.index (T := Std.U32)⟩
    · count_fields a,b,c,d,e,f
    · count_fields a,b,c,d,e,f,g,h,i,j,k,l
  small e m := by
    simp only [all,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

structure World
instance : Foreign World := {}

noncomputable instance : Calls World := by
  constructor <;> first
    | exact sizeOf_ all
    | exact readOf all
    | (intros; exact fail .undef)

/-- **`Pods` holds in this world,** where by `size_ok` and `read_ok` all these calls return. -/
theorem pods : Pods World where
  header := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := header) (by simp [all])
  command := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := command) (by simp [all])
  segment := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := segment) (by simp [all])
  section_ := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := section_) (by simp [all])
  symtab := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := symtab) (by simp [all])
  row := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := row) (by simp [all])
  linked := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := linked) (by simp [all])
  word := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := four) (by simp [all])
  id := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := id) (by simp [all])
  info := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := info) (by simp [all])

/-! What the calls return, for examples. -/

section
open bytemuck (pod_read_unaligned)
open bytemuck.anybitpattern (AnyBitPattern.Blanket)
theorem reads_header (s : Slice Std.U8) (long : s.val.length = 32) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket MachHeader64.Insts.BytemuckPodPod) s = ok (header.make s.val long) := read_is apart (e := header) (by simp [all]) s long
theorem reads_command (s : Slice Std.U8) (long : s.val.length = 8) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket LoadCommand.Insts.BytemuckPodPod) s = ok (command.make s.val long) := read_is apart (e := command) (by simp [all]) s long
theorem reads_segment (s : Slice Std.U8) (long : s.val.length = 72) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket SegmentCommand64.Insts.BytemuckPodPod) s = ok (segment.make s.val long) := read_is apart (e := segment) (by simp [all]) s long
theorem reads_section (s : Slice Std.U8) (long : s.val.length = 80) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket Section64.Insts.BytemuckPodPod) s = ok (section_.make s.val long) := read_is apart (e := section_) (by simp [all]) s long
theorem reads_symtab (s : Slice Std.U8) (long : s.val.length = 24) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket SymtabCommand.Insts.BytemuckPodPod) s = ok (symtab.make s.val long) := read_is apart (e := symtab) (by simp [all]) s long
theorem reads_row (s : Slice Std.U8) (long : s.val.length = 16) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket Nlist64.Insts.BytemuckPodPod) s = ok (row.make s.val long) := read_is apart (e := row) (by simp [all]) s long
theorem reads_linked (s : Slice Std.U8) (long : s.val.length = 16) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket LinkeditDataCommand.Insts.BytemuckPodPod) s = ok (linked.make s.val long) := read_is apart (e := linked) (by simp [all]) s long
theorem reads_four (s : Slice Std.U8) (long : s.val.length = 4) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket U32.Insts.BytemuckPodPod) s = ok (four.make s.val long) := read_is apart (e := four) (by simp [all]) s long
theorem reads_id (s : Slice Std.U8) (long : s.val.length = 24) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket DylibCommand.Insts.BytemuckPodPod) s = ok (id.make s.val long) := read_is apart (e := id) (by simp [all]) s long
theorem reads_info (s : Slice Std.U8) (long : s.val.length = 48) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket DyldInfoCommand.Insts.BytemuckPodPod) s = ok (info.make s.val long) := read_is apart (e := info) (by simp [all]) s long
theorem sizes_header : core.mem.size_of (σ := World) MachHeader64 = ok 32#usize := size_is apart (e := header) (by simp [all]) rfl
theorem sizes_command : core.mem.size_of (σ := World) LoadCommand = ok 8#usize := size_is apart (e := command) (by simp [all]) rfl
theorem sizes_segment : core.mem.size_of (σ := World) SegmentCommand64 = ok 72#usize := size_is apart (e := segment) (by simp [all]) rfl
theorem sizes_section : core.mem.size_of (σ := World) Section64 = ok 80#usize := size_is apart (e := section_) (by simp [all]) rfl
theorem sizes_symtab : core.mem.size_of (σ := World) SymtabCommand = ok 24#usize := size_is apart (e := symtab) (by simp [all]) rfl
theorem sizes_row : core.mem.size_of (σ := World) Nlist64 = ok 16#usize := size_is apart (e := row) (by simp [all]) rfl
theorem sizes_linked : core.mem.size_of (σ := World) LinkeditDataCommand = ok 16#usize := size_is apart (e := linked) (by simp [all]) rfl
theorem sizes_four : core.mem.size_of (σ := World) Std.U32 = ok 4#usize := size_is apart (e := four) (by simp [all]) rfl
theorem sizes_id : core.mem.size_of (σ := World) DylibCommand = ok 24#usize := size_is apart (e := id) (by simp [all]) rfl
theorem sizes_info : core.mem.size_of (σ := World) DyldInfoCommand = ok 48#usize := size_is apart (e := info) (by simp [all]) rfl
end

#print axioms pods

end MachoDylibWitness
