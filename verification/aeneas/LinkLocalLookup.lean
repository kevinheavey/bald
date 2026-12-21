import LocalValue.Funs

/-! Local symbols in an ordinary ELF64 input without IFUNCs or relaxation.
The planner uses this lookup directly. The eager assignment path checks
the same result in debug builds. -/
open Aeneas Aeneas.Std Result
open Locals Locals.bald_input_types Locals.bald_layout_placement
open Locals.bald_layout_merge_types Locals.bald_elf_abi
namespace LinkReference.LocalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

variable {l : LocalLayout} {obj : ObjectFile} {file index : Std.Usize} {sym : Sym}
  {r : Slice Placement} {p : Placement} {out : OutputSection}

theorem realSection (row : obj.symbols.val[index.val]? = some sym)
    (nonzero : sym.st_shndx.val ≠ 0) (ordinary : sym.st_shndx.val < 0xff00) :
    ObjectFile.impl.sym_real_section obj index = ok (some (UScalar.cast .U32 sym.st_shndx)) := by
  simp [ObjectFile.impl.sym_real_section, Slice.index_usize, row, bald_elf_types.SHN_UNDEF,
    bald_elf_types.SHN_LORESERVE, nonzero, ordinary, SectionId.impl.from_u32, lift]

theorem undefined (l : LocalLayout) (file : Std.Usize)
    (row : obj.symbols.val[index.val]? = some sym) (undef : sym.st_shndx = 0#u16) :
    value l file obj index = ok 0#u64 := by
  simp [value, Slice.index_usize, row, undef, Sym.impl.is_undef, SHN_UNDEF,
    ObjectFile.impl.sym_real_section, bald_elf_types.SHN_UNDEF, bald_elf_types.SHN_XINDEX,
    core.option.Option.is_some_and]

theorem missing (l : LocalLayout) (file : Std.Usize)
    (row : obj.symbols.val[index.val]? = none) :
    value l file obj index = fail .arrayOutOfBounds := by
  simp [value, Slice.index_usize, row]

theorem assigned (row : obj.symbols.val[index.val]? = some sym)
    (nonzero : sym.st_shndx.val ≠ 0) (ordinary : sym.st_shndx.val < 0xff00)
    (wide : obj.elf32 = false) (table : l.placements.val[file.val]? = some r)
    (cell : r.val[sym.st_shndx.val]? = some p)
    (live : 2 < p.out_sec.val)
    (placed : l.outsecs.val[(~~~ p.out_sec).val]? = some out) :
    value l file obj index = ok (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add out.addr p.offset) sym.st_value) := by
  have notAbs : sym.st_shndx.val ≠ 65521 := by omega
  have drop : p.out_sec.val ≠ 0 := by omega
  have eh : p.out_sec.val ≠ 1 := by omega
  simp [value, realSection row nonzero ordinary, Slice.index_usize, row, table,
    Sym.impl.is_undef, SHN_UNDEF, nonzero, Sym.impl.is_abs, SHN_ABS, notAbs,
    SectionId.impl.index, core.slice.Slice.get, cell, core.option.Option.is_some_and,
    value.closure.Insts.CoreOpsFunctionFnOnceTuplePairSectionIdShared4PlacementBool.call_once,
    PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq, DROPPED, PlacementTarget.impl.DROPPED,
    EH_FRAME_SEC, PlacementTarget.impl.EH_FRAME, eh, drop, PlacementTarget.impl.output_index,
    PlacementTarget.impl.output_section, PlacementTarget.impl.MERGE, live,
    OutputSectionId.impl.from_u32, placed, wide, lift]

theorem missingFile (row : obj.symbols.val[index.val]? = some sym)
    (nonzero : sym.st_shndx.val ≠ 0) (ordinary : sym.st_shndx.val < 0xff00)
    (table : l.placements.val[file.val]? = none) :
    value l file obj index = fail .arrayOutOfBounds := by
  simp [value, realSection row nonzero ordinary, Slice.index_usize, row, table,
    Sym.impl.is_undef]

theorem discarded (row : obj.symbols.val[index.val]? = some sym)
    (nonzero : sym.st_shndx.val ≠ 0) (ordinary : sym.st_shndx.val < 0xff00)
    (table : l.placements.val[file.val]? = some r)
    (cell : r.val[sym.st_shndx.val]? = some p) (dropped : p.out_sec = DROPPED) :
    value l file obj index = ok 0#u64 := by
  simp [value, realSection row nonzero ordinary, Slice.index_usize, row, table,
    Sym.impl.is_undef, SHN_UNDEF, SectionId.impl.index, core.slice.Slice.get,
    cell, core.option.Option.is_some_and,
    value.closure.Insts.CoreOpsFunctionFnOnceTuplePairSectionIdShared4PlacementBool.call_once,
    PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq, dropped, DROPPED,
    PlacementTarget.impl.DROPPED, EH_FRAME_SEC, PlacementTarget.impl.EH_FRAME]

end LinkReference.LocalValue
