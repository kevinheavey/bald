import HeaderBytes
import LayoutHeaders

/-! Two layouts that the theorems about program headers apply to: a small PIE with every kind of header that Bald writes for x86-64, and a static program. The PIE has 13 headers, so
that `.interp` starts at 0x318, as in the files of GNU ld. -/
open Aeneas Aeneas.Std Result
open bald_output_program_headers HeaderRows HeaderKinds LayoutHeaders
open SystemLink.Stages (LayoutImage Setting)
namespace ProgramHeaderExample

def small {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : Slice α := .from l (by scalar_tac)

/-- A section at an address, which is also its place in the file, less `gap`. -/
def section_ (flags : Std.U64) (type : Std.U32) (align size addr offset : Std.U64) : bald_layout_merge_types.OutputSection :=
  ⟨small [],flags,type,none,align,size,0#u64,addr,addr,offset,0#u16,0#u16,0#u8,false,0#u8,0#u8⟩

/-- `.interp`, `.note.gnu.property`, `.text`, `.eh_frame_hdr`, `.tdata`, `.dynamic` and `.bss`. -/
def sections : List bald_layout_merge_types.OutputSection := [
  section_ 2#u64 1#u32 1#u64 0x1c#u64 0x318#u64 0x318#u64,section_ 2#u64 7#u32 8#u64 0x20#u64 0x338#u64 0x338#u64,
  section_ 6#u64 1#u32 16#u64 0x80#u64 0x1000#u64 0x1000#u64,section_ 2#u64 1#u32 4#u64 0x1c#u64 0x2000#u64 0x2000#u64,
  section_ 0x403#u64 1#u32 8#u64 0x10#u64 0x3e00#u64 0x2e00#u64,section_ 3#u64 6#u32 8#u64 0x1f0#u64 0x3e10#u64 0x2e10#u64,
  section_ 3#u64 8#u32 8#u64 0x20#u64 0x4000#u64 0x3000#u64]

def segment (flags : Std.U32) (addr offset filesz memsz : Std.U64) : bald_layout_placement.Segment :=
  ⟨flags,0#usize,0#usize,addr,addr,offset,filesz,memsz,0x1000#u64⟩

def pie : ElfHeaderLayout :=
  { paged := true, arch := .X86_64, output_machine := 62#u16, osabi := 0#u8, abi_version := 0#u8, lld := false, pie := true,
    gnu_pie_executable := false, entry_addr := 0x1000#u64, e_flags := 0#u32, phnum := 13#u64, spare_program_headers := 0#u64,
    script_phdrs := none, dynamic := some ⟨some 0#u32,some 5#u32⟩, base := 0#u64, outsecs := small sections
    segments := small [segment 4#u32 0#u64 0#u64 0x358#u64 0x358#u64,segment 5#u32 0x1000#u64 0x1000#u64 0x80#u64 0x80#u64,
      segment 4#u32 0x2000#u64 0x2000#u64 0x1c#u64 0x1c#u64,segment 6#u32 0x3e00#u64 0x2e00#u64 0x200#u64 0x220#u64]
    load_align := 0x1000#u64, phdr := true, relro := some ⟨0x2e00#u64,0x3e00#u64,0x200#u64⟩, gnu_property_sec := some 1#u32
    note_segments := small [⟨0x338#u64,0x338#u64,0x20#u64,8#u64⟩], eh_hdr_sec := some 3#u32, sframe_sec := none
    tls := some ⟨0x3e00#u64,0x3e00#u64,0x2e00#u64,0x10#u64,0x10#u64,8#u64⟩
    stack_exec := false, gnu_stack := some 0#u64, openbsd_nobtcfi := false, openbsd_wxneeded := false, s390_pgste := false }

theorem outsecs : pie.outsecs.val = sections := Slice.from_val _ _
theorem segments : pie.segments.val = [segment 4#u32 0#u64 0#u64 0x358#u64 0x358#u64,segment 5#u32 0x1000#u64 0x1000#u64 0x80#u64 0x80#u64,
    segment 4#u32 0x2000#u64 0x2000#u64 0x1c#u64 0x1c#u64,segment 6#u32 0x3e00#u64 0x2e00#u64 0x200#u64 0x220#u64] := Slice.from_val _ _
theorem notes : pie.note_segments.val = [⟨0x338#u64,0x338#u64,0x20#u64,8#u64⟩] := Slice.from_val _ _

theorem usual : Usual pie where
  arch := rfl
  script := rfl
  phdr := fun _ => ⟨_,by rw [segments]; exact List.mem_cons_self ..,by decide,by decide⟩
  pgste := rfl
  align := ⟨12,by decide,by decide⟩
  loads := by
    rw [segments]
    simp only [List.forall_mem_cons]
    refine ⟨?_,?_,?_,?_,by simp⟩ <;> exact ⟨rfl,by decide,by decide,by decide,12,by decide,.inr (by decide)⟩
  relro := by rintro r ⟨⟩; decide
  tls := by rintro t ⟨⟩; rfl
  present := by
    rw [outsecs]
    rintro id (⟨⟨⟩⟩|⟨⟨⟩⟩|h)
    · decide
    · decide
    · cases h
  sorted := by rw [segments]; decide
  small := by rw [segments,notes,outsecs]; decide

theorem present : Present pie := by
  unfold Present
  rw [outsecs]
  rintro id (h|h)
  · obtain rfl : 0#u32 = id := by simpa [interpreter,pie] using h
    decide
  · obtain rfl : 5#u32 = id := by simpa [HeaderKinds.dynamic,pie] using h
    decide

/-- One of each kind, four LOADs and one run of notes. -/
theorem size : total pie = 13 := by
  unfold total HeaderRows.count nodes
  rw [segments,notes,outsecs]
  decide +kernel

/-- **The 13 headers of the PIE.** -/
theorem pie_headers : ∃ rows, program_headers pie = ok (.Ok rows) ∧ Kinds pie rows.val ∧ rows.val.length = 13 :=
  usual_headers usual present (by decide) size.symm

/-- What the loader reads of the image. -/
def image (rows : List Phdr) : LayoutImage where
  places := (sections.map place).toArray
  headers := rows.map shown
  finish := 0x3000
  pointer := 0x3e10

/-- The command asks for a program that moves, with RELRO and a stack without code. -/
def asked : Setting := { shared := false, moves := true, page := 0x1000, relro := true, now := true, stack := some false }

/-- The sections that need a header of their own. -/
def lead : List (Nat × Nat) := [(3,0),(0x6474e553,1),(0x6474e550,3),(2,5)]

theorem leads (rows : List Phdr) : Leads pie (image rows) lead where
  same := by decide +kernel
  seated := by
    rw [outsecs]
    intro kind _ id _ x at_
    simp only [image]
    rw [List.getElem?_toArray,List.getElem?_map,at_]; rfl
  noted := by
    rw [outsecs,notes]
    rintro id ⟨⟩ x at_
    obtain rfl : section_ 2#u64 7#u32 8#u64 0x20#u64 0x338#u64 0x338#u64 = x := by simpa [sections] using at_
    exact ⟨_,List.mem_cons_self ..,by decide,by decide,by decide⟩

theorem settled : Settled asked pie where
  own := fun _ => ⟨_,by rw [segments]; exact List.mem_cons_self ..,by decide,by decide⟩
  told := fun _ _ => rfl
  notes := by
    rw [notes]
    intro n mem _
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_,by rw [segments]; exact List.mem_cons_self ..,by decide,by decide,by decide⟩
  relro := by
    rintro r ⟨⟩
    refine ⟨?_,⟨segment 6#u32 0x3e00#u64 0x2e00#u64 0x200#u64 0x220#u64,by rw [segments]; simp,by decide,by decide,by decide,by decide⟩,?_⟩
    · unfold Alone; rw [outsecs]; decide +kernel
    · rw [segments]; decide +kernel

/-- **What the claim asks of these headers holds.** -/
theorem pie_read : ∃ rows, program_headers pie = ok (.Ok rows) ∧ (image rows.val).single = true ∧ (image rows.val).stacked asked = true ∧
    (image rows.val).special lead = true ∧ (image rows.val).described asked = true := by
  obtain ⟨rows,run,kinds,size⟩ := pie_headers
  have s : LayoutHeaders.Shows (image rows.val) rows.val := rfl
  exact ⟨rows,run,single s kinds,stacked s kinds (by rintro code ⟨⟩; exact ⟨rfl,rfl⟩),special s kinds (leads _),described s kinds size settled⟩

/-! ## A static program -/

def static : ElfHeaderLayout :=
  { pie with pie := false, dynamic := none, phdr := false, phnum := 10#u64, relro := some ⟨0x2e00#u64,0x3e00#u64,0x200#u64⟩ }

theorem fixed : Static static where
  toUsual := { usual with
    phdr := by rintro ⟨⟩ }
  fixed := ⟨rfl,rfl⟩
  dynamic := rfl
  stack := rfl

theorem few : count static = 10 := by
  unfold HeaderRows.count nodes
  rw [show static.segments = pie.segments from rfl,show static.note_segments = pie.note_segments from rfl,show static.outsecs = pie.outsecs from rfl,segments,notes,outsecs]
  decide +kernel

/-- **Its headers in a file** of 4 KB, whose section table is at the end. -/
theorem static_written (par : bald_par.Par) (out : Slice Std.U8) (long : out.val.length = 4096) : ∃ (v : Slice Std.U8) (h : bald_elf_abi.Ehdr) (rows : List Phdr),
    write_elf_headers par out static 0xf00#u64 4#u64 = ok (.Ok (),v) ∧
      v.val = HeaderBytes.ehdrBytes h ++ rows.flatMap HeaderBytes.phdrBytes ++ out.val.drop 624 ∧ rows.length = 10 := by
  obtain ⟨v,h,rows,run,bytes,-,-,size,-⟩ := HeaderBytes.wrote fixed par out 0xf00#u64 4#u64 (by decide) (by decide) few.symm (by decide) (by decide)
    (by rw [long]; decide)
  exact ⟨v,h,rows,run,bytes,size⟩

#print axioms pie_headers
#print axioms pie_read
#print axioms static_written
end ProgramHeaderExample
