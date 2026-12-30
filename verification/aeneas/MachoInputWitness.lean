import MachoInputBytes
import MachoReadWitness

/-! What `Pods` assumes can hold. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_types
open Stub (field)
namespace MachoInputWitness
open MachoInput MachoReadWitness
set_option maxRecDepth 8192

def dysymtab : Record := ⟨DysymtabCommand,DysymtabCommand.Insts.BytemuckPodPod,80,fun l t => t.indirectsymoff.val = num l 56 4 ∧ t.nindirectsyms.val = num l 60 4,fun l _ =>
  ⟨0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,scalar l 56,scalar l 60,0#u32,0#u32,0#u32,0#u32⟩,fun _ _ => ⟨word ..,word ..⟩⟩
def reloc : Record := ⟨RelocationInfo,RelocationInfo.Insts.BytemuckPodPod,8,RelocOf,fun l _ =>
  ⟨signed l 0,scalar l 4⟩,fun _ _ => ⟨signed_is ..,word ..⟩⟩
def build : Record := ⟨BuildVersionCommand,BuildVersionCommand.Insts.BytemuckPodPod,24,fun l c => c.platform.val = num l 8 4 ∧ c.minos.val = num l 12 4,fun l _ =>
  ⟨0#u32,0#u32,scalar l 8,scalar l 12,0#u32,0#u32⟩,fun _ _ => ⟨word ..,word ..⟩⟩
def eight : Record := ⟨Std.U64,U64.Insts.BytemuckPodPod,8,fun l x => x.val = num l 0 8,fun l _ =>
  scalar l 0,fun _ _ => wide ..⟩

def all : List Record := [header,command,segment,section_,symtab,dysymtab,row,reloc,linked,build,four,eight]

theorem apart : Apart all where
  names := by decide
  sizes e m := by
    simp only [all,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · count_fields a,b,c,d,e,f,g,h
    · count_fields a,b
    · count_fields a,b,c,d,e,f,g,h,i,j,k
    · count_fields a,b,c,d,e,f,g,h,i,j,k,l
    · count_fields a,b,c,d,e,f
    · count_fields a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t
    · count_fields a,b,c,d,e
    · count_fields a,b
    · count_fields a,b,c,d
    · count_fields a,b,c,d,e,f
    · exact ⟨RecordSize.Count.index (T := Std.U32)⟩
    · exact ⟨RecordSize.Count.index (T := Std.U64)⟩
  small e m := by
    simp only [all,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- What an ordinary object needs of the other functions. -/
def unsigned (x : Std.I32) : Result (core.result.Result Std.U64 core.num.error.TryFromIntError) := ok (if x.val < 0 then .Err () else .Ok ⟨x.bv.setWidth 64⟩)
def find (b : Std.U8) (s : Slice Std.U8) : Result (Option Std.Usize) :=
  ok (if h : s.val.findIdx (· == b) < s.val.length then some (.ofNatCore (s.val.findIdx (· == b)) (by have := s.property; scalar_tac)) else none)

structure World
instance : Foreign World := ⟨Unit⟩

noncomputable instance : Calls World := by
  constructor <;> first
    | exact sizeOf_ all
    | exact readOf all
    | exact find
    | exact unsigned
    | exact fun (r : bald_macho_references.References) _ _ => ok r
    | exact fun (_ : Slice Std.U8) => ok 0#u64
    | exact fun _ => ok ()
    | exact ok ""
    | (intros; exact fail .undef)

/-- **`Pods` holds in this world,** where by `size_ok` and `read_ok` all these calls return. -/
theorem pods : Pods World where
  header := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := header) (by simp [all])
  command := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := command) (by simp [all])
  segment := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := segment) (by simp [all])
  section_ := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := section_) (by simp [all])
  symtab := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := symtab) (by simp [all])
  dysymtab := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := dysymtab) (by simp [all])
  row := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := row) (by simp [all])
  reloc := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := reloc) (by simp [all])
  linked := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := linked) (by simp [all])
  build := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := build) (by simp [all])
  word := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := four) (by simp [all])
  wide := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := eight) (by simp [all])

/-! What the calls return, for examples. -/

section
open bytemuck (pod_read_unaligned)
open bytemuck.anybitpattern (AnyBitPattern.Blanket)
theorem reads_header (s : Slice Std.U8) (long : s.val.length = 32) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket MachHeader64.Insts.BytemuckPodPod) s = ok (header.make s.val long) := read_is apart (e := header) (by simp [all]) s long
theorem reads_command (s : Slice Std.U8) (long : s.val.length = 8) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket LoadCommand.Insts.BytemuckPodPod) s = ok (command.make s.val long) := read_is apart (e := command) (by simp [all]) s long
theorem reads_segment (s : Slice Std.U8) (long : s.val.length = 72) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket SegmentCommand64.Insts.BytemuckPodPod) s = ok (segment.make s.val long) := read_is apart (e := segment) (by simp [all]) s long
theorem reads_section (s : Slice Std.U8) (long : s.val.length = 80) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket Section64.Insts.BytemuckPodPod) s = ok (section_.make s.val long) := read_is apart (e := section_) (by simp [all]) s long
theorem reads_symtab (s : Slice Std.U8) (long : s.val.length = 24) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket SymtabCommand.Insts.BytemuckPodPod) s = ok (symtab.make s.val long) := read_is apart (e := symtab) (by simp [all]) s long
theorem reads_dysymtab (s : Slice Std.U8) (long : s.val.length = 80) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket DysymtabCommand.Insts.BytemuckPodPod) s = ok (dysymtab.make s.val long) := read_is apart (e := dysymtab) (by simp [all]) s long
theorem reads_row (s : Slice Std.U8) (long : s.val.length = 16) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket Nlist64.Insts.BytemuckPodPod) s = ok (row.make s.val long) := read_is apart (e := row) (by simp [all]) s long
theorem reads_reloc (s : Slice Std.U8) (long : s.val.length = 8) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket RelocationInfo.Insts.BytemuckPodPod) s = ok (reloc.make s.val long) := read_is apart (e := reloc) (by simp [all]) s long
theorem reads_linked (s : Slice Std.U8) (long : s.val.length = 16) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket LinkeditDataCommand.Insts.BytemuckPodPod) s = ok (linked.make s.val long) := read_is apart (e := linked) (by simp [all]) s long
theorem reads_build (s : Slice Std.U8) (long : s.val.length = 24) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket BuildVersionCommand.Insts.BytemuckPodPod) s = ok (build.make s.val long) := read_is apart (e := build) (by simp [all]) s long
theorem reads_four (s : Slice Std.U8) (long : s.val.length = 4) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket U32.Insts.BytemuckPodPod) s = ok (four.make s.val long) := read_is apart (e := four) (by simp [all]) s long
theorem reads_eight (s : Slice Std.U8) (long : s.val.length = 8) : pod_read_unaligned (σ := World) (AnyBitPattern.Blanket U64.Insts.BytemuckPodPod) s = ok (eight.make s.val long) := read_is apart (e := eight) (by simp [all]) s long
theorem sizes_header : core.mem.size_of (σ := World) MachHeader64 = ok 32#usize := size_is apart (e := header) (by simp [all]) rfl
theorem sizes_command : core.mem.size_of (σ := World) LoadCommand = ok 8#usize := size_is apart (e := command) (by simp [all]) rfl
theorem sizes_segment : core.mem.size_of (σ := World) SegmentCommand64 = ok 72#usize := size_is apart (e := segment) (by simp [all]) rfl
theorem sizes_section : core.mem.size_of (σ := World) Section64 = ok 80#usize := size_is apart (e := section_) (by simp [all]) rfl
theorem sizes_symtab : core.mem.size_of (σ := World) SymtabCommand = ok 24#usize := size_is apart (e := symtab) (by simp [all]) rfl
theorem sizes_dysymtab : core.mem.size_of (σ := World) DysymtabCommand = ok 80#usize := size_is apart (e := dysymtab) (by simp [all]) rfl
theorem sizes_row : core.mem.size_of (σ := World) Nlist64 = ok 16#usize := size_is apart (e := row) (by simp [all]) rfl
theorem sizes_reloc : core.mem.size_of (σ := World) RelocationInfo = ok 8#usize := size_is apart (e := reloc) (by simp [all]) rfl
theorem sizes_linked : core.mem.size_of (σ := World) LinkeditDataCommand = ok 16#usize := size_is apart (e := linked) (by simp [all]) rfl
theorem sizes_build : core.mem.size_of (σ := World) BuildVersionCommand = ok 24#usize := size_is apart (e := build) (by simp [all]) rfl
theorem sizes_four : core.mem.size_of (σ := World) Std.U32 = ok 4#usize := size_is apart (e := four) (by simp [all]) rfl
theorem sizes_eight : core.mem.size_of (σ := World) Std.U64 = ok 8#usize := size_is apart (e := eight) (by simp [all]) rfl
end

#print axioms pods

end MachoInputWitness
