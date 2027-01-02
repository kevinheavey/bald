import LinkCompactPlacement
import LinkGlobalMetadata

/-! For an ordinary definition, the returned st_value and the value
written back through the mutable reference agree. The output symbol
retains its input size. The two indices need not be adjacent or zero. -/
open Aeneas Aeneas.Std Result
open Globals Globals.bald_input_types Globals.bald_elf_abi Globals.bald_layout_placement
open Globals.bald_layout_merge_types Globals.bald_resolve_types
namespace LinkReference.GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 9000000

abbrev uindex (n : Std.U32) := UScalar.cast .Usize n

def address (os : OutputSection) (p : Placement) (s : Sym) :=
  core.num.U64.wrapping_add (core.num.U64.wrapping_add os.addr p.offset) s.st_value

theorem fast {c : GlobalResolveContext} {g : Global} {id : InputSymbolId}
    {obj : ObjectFile} {sym : Sym} {ps : Slice Placement} {p : Placement}
    {os : OutputSection} {number : Std.U32} {key : Slice Std.U8}
    (winner : g.def = .Section id)
    (file : c.files.val[(uindex id.file).val]? = some obj)
    (elf64 : obj.elf32 = false)
    (slot : obj.symbols.val[(uindex id.sym).val]? = some sym)
    (nz : sym.st_shndx.val ≠ 0) (inside : sym.st_shndx.val < 0xff00)
    (regular : (sym.st_info.val &&& 15) ≠ 10) (noTls : (sym.st_info.val &&& 15) ≠ 6)
    (table : c.layout.sections.placements.val[(uindex id.file).val]? = some (Placements.pack ps))
    (cell : ps.val[sym.st_shndx.val]? = some p) (live : 2 < p.out_sec.val)
    (placed : c.layout.sections.outsecs.val[(uindex (~~~ p.out_sec)).val]? = some os)
    (output : c.prep.sec_shndx.val[(uindex (~~~ p.out_sec)).val]? = some number)
    (spelling : Global.impl.name g = ok key) (index : Std.Usize) (old : SymbolValue) :
    ∃ record, GlobalResolveContext.impl.resolve_fast false c index (g,old) =
        ok (.Ok (some record),g,address os p sym) ∧
      record.symbol.st_value = address os p sym ∧ record.symbol.st_size = sym.st_size ∧
      record.name = key := by
  obtain ⟨n,sec⟩ := header number
  obtain ⟨b,binding⟩ := plain sym.st_info c.gnu_unique
  obtain ⟨_,infoEq⟩ := info g b
  obtain ⟨_,fl⟩ := variant g.variant_cc
  have fits : (uindex id.file).val ≤ Std.U32.rMax := by simp [uindex]; exact Nat.le_of_lt_succ id.file.hmax
  have secFits : sym.st_shndx.val ≤ Std.U32.rMax := by simp [Std.U32.rMax]; omega
  simp [GlobalResolveContext.impl.resolve_fast,winner,FileId.impl.index,SymbolId.impl.index,
    Slice.index_usize,uindex] at file slot table placed output fits ⊢
  simp [file,slot,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,
    nz,inside,Sym.impl.sym_type,bald_elf_types.STT_GNU_IFUNC,regular,alloc.vec.Vec.index_usize,
    table,cell,PlacementTarget.impl.output_section,PlacementTarget.impl.MERGE,
    live,OutputSectionId.impl.from_u32,InputSectionId.impl.from_usize_unchecked,
    FileId.impl.from_usize_unchecked,SectionId.impl.from_usize_unchecked,InputSectionId.impl.new,
    PlacementTarget.impl.output_index,placed,elf64,
    SymbolValue.impl.resolved,output,sec,binding,infoEq,Global.impl.visibility,
    bald_elf_types.STT_TLS,noTls,lift]
  -- Only the checked translation has the index assertions and a fallible shift.
  clear * - fits secFits fl spelling
  simp [*,address]

end LinkReference.GlobalValue
