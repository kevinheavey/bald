import DriverPcWritableHeaders

/-! Populate the translated header consumer's input from a completed
address pass. Only the fields used by the writer are constrained here.
The Rust constructor joining the crates remains outside translation. -/
open Aeneas Aeneas.Std Result
namespace DriverPcRetentionLayout
open DriverPcWritable DriverAddressPass
open DriverRoutePages (Copies)
open HeaderHandover (Layout)
open LoadStage
open scoped DriverAddressPass.Route

/-- The header copy conditions are jointly satisfiable, independently
of the values in unrelated fields of the supplied layout. -/
theorem fill {σ : Type} [bald_output_header_layout.Foreign σ]
    {p i xs ys ss after v n o a scan last}
    (pass : Pass p i xs ys ss after v n o a scan last) (base : Layout (σ := σ)) :
    ∃ x : Layout (σ := σ), Stores x xs ys none stackPair scan a.relro true ∧
      Copies x last n true stackPair ∧ x.sections.order.val = after.val ∧
      x.image.spare_program_headers.val = 0 := by
  obtain ⟨no,_,_,nil⟩ := pass.calls.scan.emptyResults pass.input pass.flags
  let x : Layout (σ := σ) :=
    { base with
      target := { base.target with lld := false, arch := .X86_64, output_machine := 62#u16 }
      script := { base.script with script_phdrs := none }
      sections := { base.sections with outsecs := ⟨over output ys⟩, order := ⟨after⟩ }
      synthetic := { base.synthetic with
        eh_hdr_sec := none, interp_phdr := none, tls := none,
        tp_addr := scan.pointer }
      dynamic := { base.dynamic with
        info := none, relro_addr := a.relro.address,
        relro_offset := a.relro.offset, relro_size := a.relro.size }
      image := { base.image with
        segments := ⟨over exportSegment last⟩, load_align := 4096#u64, phdr := false,
        s390_pgste := false, openbsd_nobtcfi := false, openbsd_wxneeded := false,
        gnu_stack := stackPair.1, stack_exec := stackPair.2, note_segs := alloc.vec.Vec.new _,
        phnum := 4#u64, spare_program_headers := 0#u64 }
      metadata := { base.metadata with gnu_property := none, sframe := none } }
  refine ⟨x,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,
    ⟨?_,rfl,rfl,rfl,rfl,?_⟩,rfl,rfl⟩
  · exact Slice.from_val _ _
  · rw [nil]; rfl
  · rw [no]; simp [x]
  · exact Slice.from_val _ _
  · rw [pass.count]; rfl

/-- A concrete inhabitant for fields outside the header projection.
Foreign types are abstract and no foreign implementation is executed. -/
private abbrev model : bald_output_header_layout.Foreign Unit :=
  ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,
    Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,
    fun _ => Unit,fun _ => Unit,Unit,Unit,fun _ => Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

private def nil {T : Type} : alloc.vec.Vec T := alloc.vec.Vec.new T

attribute [local instance] model in
private def template : bald_output_header_layout.bald_layout_types.Layout (σ := Unit) :=
  { target := ⟨.X86_64,62#u16,0#u32,0#u8,0#u8,⟨false,0#u8⟩,false,false,false,
      ⟨false,none,false,.None,false,false,false,false,none,.None,.None⟩,0#u64,false,false⟩
    script := ⟨nil,⟨[]⟩,nil,nil,none,none,none⟩
    sections := ⟨none,nil,nil,nil,nil,(),(),(),(),⟨nil⟩,false,nil,false,nil,nil,nil⟩
    synthetic := ⟨(),none,0#u64,0#u64,none,none,0#u64,nil,
      ⟨0#u32,0#u8,nil,0#u64,0#usize,0#u64,nil,false,.Omit,none,none,.None,false,false⟩,
      none,none,none,⟨⟨[]⟩,nil,⟨[]⟩,⟨[]⟩⟩,0#u64,0#u64,nil,none,none,0#u64,none⟩
    dynamic := ⟨none,0#u64,0#u64,0#u64,false,false,false,false⟩
    relocations := ⟨nil,nil,nil,nil,(),nil,nil,(),none,(),⟨[]⟩,none⟩
    image := ⟨true,nil,4194304#u64,4096#u64,false,0#u64,0#u64,0#u64,0#u64,
      false,nil,false,false,none,false,false,false,nil,4096#u64,false,none,.Off⟩
    symbols := ⟨nil,⟨nil,(),none⟩,nil,false,none⟩
    metadata := ⟨none,none,none,none,none,none,none,false⟩
    warnings := nil }

/-- No layout inhabitance or field-copy hypothesis is necessary to
produce a consumer input for this pass. -/
theorem witness {p i xs ys ss after v n o a scan last}
    (pass : Pass p i xs ys ss after v n o a scan last) :
    ∃ σ : Type, ∃ _inst : bald_output_header_layout.Foreign σ, ∃ x : Layout (σ := σ),
      Stores x xs ys none stackPair scan a.relro true ∧ Copies x last n true stackPair ∧
      x.sections.order.val = after.val ∧ x.image.spare_program_headers.val = 0 :=
  ⟨Unit,model,@fill Unit model _ _ _ _ _ _ _ _ _ _ _ _ pass template⟩

#print axioms fill
#print axioms witness
end DriverPcRetentionLayout
