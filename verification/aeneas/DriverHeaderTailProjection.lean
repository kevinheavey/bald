import HeaderHandover
import DriverProductionExtentPlan

/-! One static x86-64 specialization of the field copies in bald-output
and bald-output-content. The source is the layout passed to the translated
header conversion. The symbol and property records abstracted by that
extraction have explicit projections below. -/
namespace DriverHeaderTail
open Aeneas Aeneas.Std Result LoadStage HeaderHandover DriverProductionExtent
variable {δ : Type} [bald_output_header_layout.Foreign δ]

abbrev Symbol := bald_output_header_layout.bald_elf_abi.Sym × Slice Std.U8

/-- GlobalSymbols is abstract in OutputHeaderLayout. Expose its records
in the chunks used by symbol_metadata and the bounded prefix from
bald-layout-records::GlobalSymbols::new. The chunk boundaries do not
affect the length of either table. -/
structure Globals where
  chunks : List (List Symbol)
  locals : Nat
  bounded : locals ≤ chunks.flatten.length

def nameBytes (vs : List Symbol) := (vs.map fun v => v.2.val.length + 1).sum

theorem chunkBytes (cs : List (List Symbol)) :
    (cs.map nameBytes).sum = nameBytes cs.flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,List.sum_cons,ih]; simp [nameBytes]

#print axioms chunkBytes

/-- The output layout exposes full locals directly. An indexed chunk
and the global table each have a separate private backing store. -/
structure GlobalsOf (δ : Type) [bald_output_header_layout.Foreign δ] where
  globalRows : bald_output_header_layout.bald_layout_records.GlobalSymbols (σ := δ) Symbol → Globals
  indexed : bald_output_header_layout.bald_layout_locals.Indexed (σ := δ) → List Symbol

def localRecords (indexed : bald_output_header_layout.bald_layout_locals.Indexed (σ := δ) → List Symbol) :
    bald_output_header_layout.bald_layout_locals.LocalChunk (σ := δ) → List Symbol
  | .Full s => s.val
  | .Indexed file => indexed file

/-- Copy the layout architecture into both independent translations. -/
def arches : From.Arch → bald_output_section_headers.bald_elf_types.Arch ×
    bald_output_notes.bald_elf_types.Arch
  | .X86_64 => (.X86_64,.X86_64)
  | .Aarch64 => (.Aarch64,.Aarch64)
  | .Riscv64 => (.Riscv64,.Riscv64)
  | .X86 => (.X86,.X86)
  | .Riscv32 => (.Riscv32,.Riscv32)
  | .Sh4 => (.Sh4,.Sh4)
  | .Arm => (.Arm,.Arm)
  | .S390x => (.S390x,.S390x)
  | .LoongArch64 => (.LoongArch64,.LoongArch64)
  | .LoongArch32 => (.LoongArch32,.LoongArch32)
  | .Ppc64 => (.Ppc64,.Ppc64)
  | .Ppc64V1 => (.Ppc64V1,.Ppc64V1)
  | .Sparc64 => (.Sparc64,.Sparc64)
  | .M68k => (.M68k,.M68k)
  | .Aarch64Be => (.Aarch64Be,.Aarch64Be)
  | .ArmBe => (.ArmBe,.ArmBe)
  | .Riscv64Be => (.Riscv64Be,.Riscv64Be)
  | .Riscv32Be => (.Riscv32Be,.Riscv32Be)
  | .Sh4Be => (.Sh4Be,.Sh4Be)
  | .Ppc32 => (.Ppc32,.Ppc32)
  | .Ppc64Be => (.Ppc64Be,.Ppc64Be)
  | .Amdgpu => (.Amdgpu,.Amdgpu)
  | .X32 => (.X32,.X32)

theorem x86 (a : From.Arch) :
    (arches a).1 = .X86_64 ↔ a = .X86_64 := by cases a <;> simp [arches]

#print axioms x86

def asNote (s : Out.Section) : NoteBytes.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command,
    align := s.align, size := s.size, entsize := s.entsize, addr := s.addr, lma := s.lma,
    offset := s.offset, rank := s.rank, mbind_node := s.mbind_node, inputs := s.inputs,
    script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

variable (l : Layout (σ := δ))

def elf : HeaderStage.Layout := given (written l none)

def sections : Slice Out.Section := over LayoutRows.out (elf l).outsecs

theorem sectionValues :
    (sections l).val = l.sections.outsecs.val.map (LayoutRows.out ∘ given_section) := by
  simp only [sections,elf,given,written,over,Slice.from_val,slice_val,List.map_map]

/-- The section and option copies do not depend on how a present property
is converted or how a build ID is sized. Neither is present on this route. -/
structure Payload (δ : Type) [bald_output_header_layout.Foreign δ] where
  properties : alloc.vec.Vec (bald_output_header_layout.bald_layout_records.GnuProperty (σ := δ)) →
    Slice bald_output_notes.bald_layout_records.GnuProperty
  size : bald_output_header_layout.bald_args_elf.BuildId → Std.Usize

def notes (p : Payload δ) : bald_output_notes.NoteLayout :=
  { arch := (arches l.target.arch).2, lld := l.target.lld, outsecs := over asNote (sections l)
    gnu_property := l.metadata.gnu_property.map fun v => ⟨v.section,p.properties v.value⟩
    riscv_attributes := l.metadata.riscv_attributes.map fun v => ⟨v.section,v.value.slice⟩
    package := l.metadata.package.map fun v => ⟨v.section,v.value.slice⟩
    memtag := l.metadata.memtag.map fun v => ⟨v.section,v.value⟩
    build_id := l.metadata.build_id.map fun v => ⟨v.section,p.size v.value⟩ }

def own : Slice NoteBytes.Own := l.sections.linker_contents.slice

/-- In either form of a local chunk each name occupies
its own bytes plus one NUL, as in bald-output-build::symbol_metadata. -/
def requestFrom (tail : bald_output_section_headers.TailLayout) (read : GlobalsOf δ)
    (strip : Bool) : Request :=
  let localChunks := l.symbols.symtab.local_chunks.val.map (localRecords (δ := δ) read.indexed)
  let globals := read.globalRows l.symbols.symtab.global_syms
  { tail, dataEnd := l.image.file_data_end, strip
    locals := (localChunks.map List.length).sum
    localNames := localChunks.map nameBytes
    globals := globals.chunks.flatten.length, localGlobals := globals.locals, globalNames := globals.chunks.map nameBytes }

theorem coordinates (a : BaldStage.Addresses) (same : a.outputs = (sections l).val)
    (p : Payload δ) :
    ∀ (k : Nat) (o : NoteBytes.Section), (notes l p).outsecs.val[k]? = some o →
      ∃ u : Out.Section, a.outputs[k]? = some u ∧ u.offset.val = o.offset.val ∧ u.size.val = o.size.val ∧
        u.sh_type.val = o.sh_type.val ∧ u.flags.val = o.flags.val := by
  intro k o hit
  simp only [notes,over,Slice.from_val,List.getElem?_map] at hit
  obtain ⟨u,get,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨u,by rw [same]; exact get,rfl,rfl,rfl,rfl⟩

#print axioms sectionValues
#print axioms coordinates
end DriverHeaderTail
