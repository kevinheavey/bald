import OutputHeaderLayout
import OutputProgramHeaders
import LayoutRows
import NameBytes
import RelrOctets
import LoopRun

/-! `bald_output_header_layout::of` gives the header writer its part of a finished layout. The writer's translation has
types of its own for the same Rust structures, and `given` goes from one to the other. -/
open Aeneas Aeneas.Std Result
namespace HeaderHandover
open LoadStage (over)
namespace From
abbrev Section := bald_output_header_layout.bald_layout_merge_types.OutputSection
abbrev Headers := bald_output_header_layout.bald_output_program_headers.ElfHeaderLayout
abbrev Arch := bald_output_header_layout.bald_elf_types.Arch
abbrev Phdr := bald_output_header_layout.bald_elf_abi.Phdr
abbrev Id := bald_output_header_layout.bald_layout_merge_types.OutputSectionId
end From
abbrev Section := bald_output_program_headers.bald_layout_merge_types.OutputSection
abbrev Headers := bald_output_program_headers.ElfHeaderLayout

def arch : From.Arch → bald_output_program_headers.bald_elf_types.Arch
  | .X86_64 => .X86_64
  | .Aarch64 => .Aarch64
  | .Riscv64 => .Riscv64
  | .X86 => .X86
  | .Riscv32 => .Riscv32
  | .Sh4 => .Sh4
  | .Arm => .Arm
  | .S390x => .S390x
  | .LoongArch64 => .LoongArch64
  | .LoongArch32 => .LoongArch32
  | .Ppc64 => .Ppc64
  | .Ppc64V1 => .Ppc64V1
  | .Sparc64 => .Sparc64
  | .M68k => .M68k
  | .Aarch64Be => .Aarch64Be
  | .ArmBe => .ArmBe
  | .Riscv64Be => .Riscv64Be
  | .Riscv32Be => .Riscv32Be
  | .Sh4Be => .Sh4Be
  | .Ppc32 => .Ppc32
  | .Ppc64Be => .Ppc64Be
  | .Amdgpu => .Amdgpu
  | .X32 => .X32

def given_section (s : From.Section) : Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

def given (l : From.Headers) : Headers :=
  { paged := l.paged, arch := arch l.arch, output_machine := l.output_machine, osabi := l.osabi, abi_version := l.abi_version,
    lld := l.lld, pie := l.pie, gnu_pie_executable := l.gnu_pie_executable, entry_addr := l.entry_addr, e_flags := l.e_flags,
    phnum := l.phnum, spare_program_headers := l.spare_program_headers
    script_phdrs := l.script_phdrs.map (over fun p => ⟨p.p_type,p.p_flags,p.p_offset,p.p_vaddr,p.p_paddr,p.p_filesz,p.p_memsz,p.p_align⟩)
    dynamic := l.dynamic.map fun d => ⟨d.interp,d.dynamic⟩
    base := l.base, outsecs := over given_section l.outsecs
    segments := over (fun s => ⟨s.flags,s.first,s.last,s.vaddr,s.paddr,s.offset,s.filesz,s.memsz,s.align⟩) l.segments
    load_align := l.load_align, phdr := l.phdr
    relro := l.relro.map fun r => ⟨r.offset,r.addr,r.size⟩
    gnu_property_sec := l.gnu_property_sec
    note_segments := over (fun n => ⟨n.offset,n.address,n.size,n.align⟩) l.note_segments
    eh_hdr_sec := l.eh_hdr_sec, sframe_sec := l.sframe_sec
    tls := l.tls.map fun t => ⟨t.vaddr,t.paddr,t.offset,t.filesz,t.memsz,t.align⟩
    stack_exec := l.stack_exec, gnu_stack := l.gnu_stack, openbsd_nobtcfi := l.openbsd_nobtcfi
    openbsd_wxneeded := l.openbsd_wxneeded, s390_pgste := l.s390_pgste }

variable {σ : Type} [bald_output_header_layout.Foreign σ]
abbrev Layout := bald_output_header_layout.bald_layout_types.Layout (σ := σ)

/-- A loaded section with the name of a note with properties. -/
def Titled (o : From.Section) : Prop := o.flags.val.testBit 1 ∧ NameBytes.bytes o.name = ".note.gnu.property".toUTF8.data.toList.map (·.toNat)

/-- The section with the merged properties: it is loaded and has the name of such a note. -/
def Property (order : List From.Id) (outsecs : List From.Section) (found : Option From.Id) : Prop :=
  ∀ id, found = some id → id ∈ order ∧ ∃ o, outsecs[UScalar.val (ty := .U32) id]? = some o ∧ Titled o

-- One overflow mode wraps where the other adds.
set_option linter.unusedSimpArgs false in
theorem property (merged : Bool) (order : Slice From.Id) (outsecs : Slice From.Section)
    (inside : ∀ id ∈ order.val, UScalar.val (ty := .U32) id < outsecs.val.length) :
    ∃ found, bald_output_header_layout.gnu_property merged order outsecs = ok found ∧ (merged = false → found = none) ∧
      Property order.val outsecs.val found ∧
      -- No section has the name if it finds none.
      (merged = true → found = none → ∀ id ∈ order.val, ∀ o, outsecs.val[UScalar.val (ty := .U32) id]? = some o → ¬Titled o) := by
  unfold bald_output_header_layout.gnu_property
  cases merged
  · exact ⟨none,by simp,fun _ => rfl,fun _ h => (by cases h),by simp⟩
  have out := LoopRun.run (fun at_ : Std.Usize => bald_output_header_layout.gnu_property_loop.body order outsecs at_) order.val.length
    (fun k at_ => at_.val = k ∧ ∀ j < k, ∀ id, order.val[j]? = some id → ∀ o, outsecs.val[UScalar.val (ty := .U32) id]? = some o → ¬Titled o)
    (fun r : Option From.Id => Property order.val outsecs.val r ∧ (r = none → ∀ id ∈ order.val, ∀ o, outsecs.val[UScalar.val (ty := .U32) id]? = some o → ¬Titled o))
    ?_ 0 0#usize ⟨rfl,fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · obtain ⟨found,run,p,all_⟩ := out
    exact ⟨found,run,by simp,p,fun _ => all_⟩
  rintro k at_ ⟨rfl,before⟩
  unfold bald_output_header_layout.gnu_property_loop.body
  by_cases lt : at_.val < order.val.length
  · have more : at_ < Slice.len order := by scalar_tac
    simp only [more,ite_true]
    have f : order.val[at_.val]? = some order.val[at_.val] := List.getElem?_eq_getElem lt
    generalize order.val[at_.val] = id at f
    have mem := List.mem_of_getElem? f
    rw [LoopRun.peek f]
    simp only [bind_ok,bald_output_header_layout.bald_layout_merge_types.OutputSectionId.index]
    have small := inside id mem
    have same : (UScalar.cast .Usize (src_ty := .U32) id).val = UScalar.val (ty := .U32) id := by
      simp
    have g : outsecs.val[(UScalar.cast .Usize (src_ty := .U32) id).val]? = some outsecs.val[UScalar.val (ty := .U32) id] := by
      rw [same]; exact List.getElem?_eq_getElem small
    generalize outsecs.val[UScalar.val (ty := .U32) id] = o at g
    rw [LoopRun.peek g]
    rw [same] at g
    obtain ⟨next,plus,wrap,after⟩ := LoopRun.up at_ (by scalar_tac)
    have mask : bald_output_header_layout.bald_elf_types.SHF_ALLOC = ok 2#u64 := by
      unfold bald_output_header_layout.bald_elf_types.SHF_ALLOC; rfl
    simp only [bind_ok,mask,lift]
    -- This section doesn't have the name either.
    have further (no : ¬Titled o) : ∀ j < at_.val + 1, ∀ id, order.val[j]? = some id → ∀ o, outsecs.val[UScalar.val (ty := .U32) id]? = some o → ¬Titled o := by
      intro j h id' f' o' g'
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact before j h id' f' o' g'
      · obtain rfl := Option.some.inj (f.symm.trans f')
        obtain rfl := Option.some.inj (g.symm.trans g')
        exact no
    by_cases bit : o.flags &&& 2#u64 != 0#u64
    · simp only [bit,ite_true]
      have even : (o.flags &&& 2#u64).val ≠ 0 := fun z => by simp [UScalar.eq_equiv,z] at bit
      have flag : o.flags.val.testBit 1 := by
        have e := Nat.and_two_pow o.flags.val 1
        cases b : o.flags.val.testBit 1
        · rw [b] at e; exact absurd (by simpa using e) even
        · rfl
      generalize c : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 o.name _ = r
      obtain ⟨b,rfl⟩ : ∃ b, r = ok b := by
        rw [← c]; simp [Relr.Extracted.equalBytes]
      have named := NameBytes.literal c
      cases b
      · simp only [bind_ok,Bool.false_eq_true,ite_false,plus,wrap]
        refine .inl ⟨next,rfl,lt,after,further fun t => ?_⟩
        exact Bool.false_ne_true (named.mpr (t.2.trans (by decide +kernel)))
      · simp only [bind_ok,ite_true]
        refine .inr ⟨_,rfl,fun other h => ?_,by simp⟩
        obtain rfl : id = other := by simpa using h
        exact ⟨mem,o,g,flag,(named.mp rfl).trans (by decide +kernel)⟩
    · simp only [bit,Bool.false_eq_true,ite_false,plus,wrap,bind_ok]
      refine .inl ⟨next,rfl,lt,after,further fun t => bit ?_⟩
      rw [SectionStep.flag o.flags 2#u64 1 rfl]; exact t.1
  · have more : ¬at_ < Slice.len order := by scalar_tac
    simp only [more,ite_false]
    refine .inr ⟨none,rfl,fun _ h => (by simp at h),fun _ id mem o g => ?_⟩
    obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    exact before j (by omega) _ (List.getElem?_eq_getElem lt) o g

theorem slice_val {T : Type} (v : alloc.vec.Vec T) : v.slice.val = v.val := by
  rfl

theorem deref {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.deref v = v.slice := by
  apply Slice.ext
  simp only [alloc.vec.Vec.deref]
  show (Slice.from v.val _).val = v.val
  simp

/-- What a static link leaves empty. -/
structure Static (x : Layout (σ := σ)) : Prop where
  info : x.dynamic.info = none
  interp : x.synthetic.interp_phdr = none
  script : x.script.script_phdrs = none
  inside : ∀ id ∈ x.sections.order.val, UScalar.val (ty := .U32) id < x.sections.outsecs.val.length

/-- The writer's part of the layout of a static link. -/
def written (x : Layout (σ := σ)) (found : Option From.Id) : From.Headers :=
  { paged := x.image.paged, arch := x.target.arch, output_machine := x.target.output_machine, osabi := x.target.osabi
    abi_version := x.target.abi_version, lld := x.target.lld, pie := x.image.pie
    gnu_pie_executable := x.image.pie && !x.dynamic.shared && !x.target.lld, entry_addr := x.image.entry_addr
    e_flags := x.target.e_flags, phnum := x.image.phnum, spare_program_headers := x.image.spare_program_headers
    script_phdrs := none, dynamic := none, base := x.image.base, outsecs := x.sections.outsecs.slice
    segments := x.image.segments.slice, load_align := x.image.load_align, phdr := x.image.phdr
    relro := if x.dynamic.relro_size = 0#u64 then none else some ⟨x.dynamic.relro_offset,x.dynamic.relro_addr,x.dynamic.relro_size⟩
    gnu_property_sec := found, note_segments := x.image.note_segs.slice, eh_hdr_sec := x.synthetic.eh_hdr_sec
    sframe_sec := x.metadata.sframe.map fun s => s.section
    tls := x.synthetic.tls, stack_exec := x.image.stack_exec, gnu_stack := x.image.gnu_stack
    openbsd_nobtcfi := x.image.openbsd_nobtcfi, openbsd_wxneeded := x.image.openbsd_wxneeded, s390_pgste := x.image.s390_pgste }

/-- `of` returns this for each static link. -/
theorem handed {x : Layout (σ := σ)} (s : Static x) : ∃ found, bald_output_header_layout.of x = ok (written x found) ∧
    (x.metadata.gnu_property = none → found = none) ∧ Property x.sections.order.val x.sections.outsecs.val found := by
  obtain ⟨found,run,none_,p,-⟩ := property x.metadata.gnu_property.isSome x.sections.order.slice x.sections.outsecs.slice s.inside
  refine ⟨found,?_,fun e => none_ (by rw [e]; rfl),p⟩
  have dyn : bald_output_header_layout.dynamic x = ok none := by
    unfold bald_output_header_layout.dynamic; simp [s.info,s.interp]
  have relro : bald_output_header_layout.relro x.dynamic = ok (written x found).relro := by
    unfold bald_output_header_layout.relro written; split <;> rfl
  have sframe : bald_output_header_layout.sframe x = ok (written x found).sframe_sec := by
    unfold bald_output_header_layout.sframe written; cases x.metadata.sframe <;> rfl
  unfold bald_output_header_layout.of
  have run : bald_output_header_layout.gnu_property (core.option.Option.is_some x.metadata.gnu_property)
      x.sections.order.slice x.sections.outsecs.slice = ok found := run
  simp only [deref,dyn,relro,sframe,run,s.script,core.option.Option.as_deref,bind_ok]
  cases a : x.image.pie <;> cases b : x.dynamic.shared <;> cases c : x.target.lld <;> simp [written,a,b,c]

#print axioms handed

/-- What `OrdinaryStage` says about the start of RELRO is what the proof of the header writer assumes about it. -/
theorem fenced {x : Layout (σ := σ)} {found : Option From.Id} {a : BaldStage.Addresses}
    (fence : x.dynamic.relro_size.val ≠ 0 → LayoutStage.Fence a x.dynamic.relro_addr.val x.dynamic.relro_offset.val) :
    LayoutRows.Protected (given (written x found)) a := by
  intro r there
  by_cases z : x.dynamic.relro_size = 0#u64
  · simp [given,written,z] at there
  · obtain rfl : _ = r := by simpa [given,written,z] using there
    exact fence fun e => z (UScalar.eq_of_val_eq e)

/-- The writer finds the section with the merged properties among the loaded ones. -/
theorem merged {x : Layout (σ := σ)} {found : Option From.Id} (p : Property x.sections.order.val x.sections.outsecs.val found) :
    ∀ id s, (given (written x found)).gnu_property_sec = some id → (given (written x found)).outsecs.val[UScalar.val (ty := .U32) id]? = some s →
      s.flags.val &&& 2 ≠ 0 := by
  intro id s here there
  obtain ⟨-,o,f,flag,-⟩ := p id here
  have : (given (written x found)).outsecs.val = x.sections.outsecs.val.map given_section := by
    simp [given,written,LoadStage.over,slice_val]
  rw [this,List.getElem?_map,f] at there
  obtain rfl := Option.some.inj there
  have e := Nat.and_two_pow o.flags.val 1
  rw [flag] at e
  show o.flags.val &&& 2 ≠ 0
  rw [show (2 : Nat) = 2^1 from rfl,e]; decide

#print axioms fenced
#print axioms merged
end HeaderHandover
