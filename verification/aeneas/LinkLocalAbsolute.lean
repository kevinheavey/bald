import LinkLocalLookup

/-! For SHN_ABS the fallback reads the same symbol a second time and
returns its value before consulting the deletion or merge maps. -/
open Aeneas Aeneas.Std Result
open Locals Locals.bald_input_types Locals.bald_layout_placement
open Locals.bald_layout_merge_types Locals.bald_elf_abi
namespace LinkReference.LocalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

variable {l : LocalLayout} {obj : ObjectFile} {file index : Std.Usize} {sym : Sym}

private theorem narrow (h : index.val ≤ Std.U32.rMax) :
    (UScalar.cast .U32 index).val = index.val := by
  simp [Std.U32.rMax] at *
  omega

theorem fixed (row : obj.symbols.val[index.val]? = some sym)
    (absolute : sym.st_shndx = 65521#u16) (small : index.val ≤ Std.U32.rMax)
    (f : FileId) (os : Slice OutputSection) (merge : Slice FragMap) (deletions : Deletions) :
    bald_layout_assign_symbols.section_sym_value obj ⟨f, UScalar.cast .U32 index⟩ none os merge
      deletions = ok (.Ok sym.st_value) := by
  simp [bald_layout_assign_symbols.section_sym_value, SymbolId.impl.index, Slice.index_usize,
    narrow small, row, Sym.impl.is_abs, absolute, SHN_ABS]

/-- Only the debug build asserts the bounds before the two casts. -/
private theorem inputId (file index : Std.Usize) :
    file.val ≤ Std.U32.rMax → index.val ≤ Std.U32.rMax →
    InputSymbolId.impl.from_usize_unchecked file index =
      ok ⟨UScalar.cast .U32 file, UScalar.cast .U32 index⟩ := by
  simp +contextual [InputSymbolId.impl.from_usize_unchecked, FileId.impl.from_usize_unchecked,
    SymbolId.impl.from_usize_unchecked, InputSymbolId.impl.new, lift]

theorem absolute_eval (row : obj.symbols.val[index.val]? = some sym)
    (abs : sym.st_shndx = 65521#u16) (wide : obj.elf32 = false)
    (fits : file.val ≤ Std.U32.rMax) (small : index.val ≤ Std.U32.rMax) :
    evaluate l file obj index = ok (sym.st_value,none,false) := by
  simp [evaluate, Locals.placed, without_place, other_address, wrapped, Slice.index_usize, row, abs, Sym.impl.is_undef, SHN_UNDEF,
    ObjectFile.impl.sym_real_section, bald_elf_types.SHN_UNDEF, bald_elf_types.SHN_XINDEX,
    bald_elf_types.SHN_LORESERVE, core.option.Option.is_none, core.option.Option.is_some_and, Sym.impl.is_abs, SHN_ABS, absoluteAddress,
    inputId file index fits small,
    Deletions.Insts.CoreDefaultDefault.default, fixed row abs small, core.result.Result.unwrap_or, wide]

theorem absolute (row : obj.symbols.val[index.val]? = some sym)
    (abs : sym.st_shndx = 65521#u16) (wide : obj.elf32 = false)
    (fits : file.val ≤ Std.U32.rMax) (small : index.val ≤ Std.U32.rMax) :
    value l file obj index = ok sym.st_value := by
  simp only [value,absolute_eval row abs wide fits small,bind_ok]
  rfl

end LinkReference.LocalValue
