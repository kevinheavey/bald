import LocalValue.Funs

/-! Local symbols in an ordinary ELF64 input without IFUNCs or relaxation.
The thunk planner and the eager non-cursor walk share the translated
ordinary address calculation. -/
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

theorem undefined_eval (l : LocalLayout) (file : Std.Usize)
    (row : obj.symbols.val[index.val]? = some sym) (undef : sym.st_shndx = 0#u16) :
    evaluate l file obj index = ok (0#u64,none,false) := by
  simp [evaluate, Locals.placed, frame_label, section_address, Slice.index_usize, row, undef, Sym.impl.is_undef, SHN_UNDEF,
    ObjectFile.impl.sym_real_section, bald_elf_types.SHN_UNDEF, bald_elf_types.SHN_XINDEX,
    core.option.Option.is_some_and]

theorem undefined (l : LocalLayout) (file : Std.Usize)
    (row : obj.symbols.val[index.val]? = some sym) (undef : sym.st_shndx = 0#u16) :
    value l file obj index = ok 0#u64 := by
  simp only [value,undefined_eval l file row undef,bind_ok]
  rfl

theorem missing (l : LocalLayout) (file : Std.Usize)
    (row : obj.symbols.val[index.val]? = none) :
    value l file obj index = fail .arrayOutOfBounds := by
  simp [value, evaluate, Locals.placed, Slice.index_usize, row]

/-- The eager walk calls this same function for any live ordinary local.
The complemented output index must resolve before adding either offset. -/
theorem liveAddress (s : SectionId) (v : Std.U64) (live : 2 < p.out_sec.val)
    {os : Slice OutputSection} (placed : os.val[(~~~ p.out_sec).val]? = some out) :
    ordinary_address os (some (s,p)) false v = ok (some (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add out.addr p.offset) v)) := by
  simp [ordinary_address, PlacementTarget.impl.output_section, PlacementTarget.impl.MERGE,
    OutputSectionId.impl.from_u32, OutputSectionId.impl.index, live, Slice.index_usize, placed, lift]

theorem missingOutput (s : SectionId) (v : Std.U64) (live : 2 < p.out_sec.val)
    {os : Slice OutputSection} (missing : os.val[(~~~ p.out_sec).val]? = none) :
    ordinary_address os (some (s,p)) false v = fail .arrayOutOfBounds := by
  simp [ordinary_address, PlacementTarget.impl.output_section, PlacementTarget.impl.MERGE,
    OutputSectionId.impl.from_u32, OutputSectionId.impl.index, live, Slice.index_usize, missing, lift]

theorem specialAddress (os : Slice OutputSection) (s : SectionId) (v : Std.U64)
    (tag : p.out_sec.val ≤ 2) :
    ordinary_address os (some (s,p)) false v = ok none := by
  simp [ordinary_address, PlacementTarget.impl.output_section, PlacementTarget.impl.MERGE,
    Nat.not_lt_of_ge tag]

theorem absoluteAddress (os : Slice OutputSection) (cell : Option (SectionId × Placement)) (v : Std.U64) :
    ordinary_address os cell true v = ok none := by rfl

theorem evaluatedAt {sec : SectionId} (row : obj.symbols.val[index.val]? = some sym)
    (nonzero : sym.st_shndx.val ≠ 0) (notAbs : sym.st_shndx.val ≠ 65521)
    (read : ObjectFile.impl.sym_real_section obj index = ok (some sec))
    (wide : obj.elf32 = false) (table : l.placements.val[file.val]? = some r)
    (cell : r.val[sec.val]? = some p)
    (live : 2 < p.out_sec.val)
    (placed : l.outsecs.val[(~~~ p.out_sec).val]? = some out) :
    evaluate l file obj index = ok (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add out.addr p.offset) sym.st_value,some (sec,p),false) := by
  have drop : p.out_sec.val ≠ 0 := by omega
  have eh : p.out_sec.val ≠ 1 := by omega
  simp [evaluate, Locals.placed, frame_label, section_address, read, Slice.index_usize, row, table,
    Sym.impl.is_undef, SHN_UNDEF, nonzero, Sym.impl.is_abs, SHN_ABS, notAbs,
    SectionId.impl.index, core.slice.Slice.get, cell, core.option.Option.is_none, core.option.Option.is_some_and,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    evaluate.closure.Insts.CoreOpsFunctionFnOnceTuplePairSectionIdShared3PlacementBool.call_once,
    PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq, DROPPED, PlacementTarget.impl.DROPPED,
    EH_FRAME_SEC, PlacementTarget.impl.EH_FRAME, eh, drop, liveAddress _ _ live placed, wide]

theorem assignedAt {sec : SectionId} (row : obj.symbols.val[index.val]? = some sym)
    (nonzero : sym.st_shndx.val ≠ 0) (notAbs : sym.st_shndx.val ≠ 65521)
    (read : ObjectFile.impl.sym_real_section obj index = ok (some sec))
    (wide : obj.elf32 = false) (table : l.placements.val[file.val]? = some r)
    (cell : r.val[sec.val]? = some p)
    (live : 2 < p.out_sec.val)
    (placed : l.outsecs.val[(~~~ p.out_sec).val]? = some out) :
    value l file obj index = ok (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add out.addr p.offset) sym.st_value) := by
  simp only [value,evaluatedAt row nonzero notAbs read wide table cell live placed,bind_ok]
  rfl

theorem assigned (row : obj.symbols.val[index.val]? = some sym)
    (nonzero : sym.st_shndx.val ≠ 0) (ordinary : sym.st_shndx.val < 0xff00)
    (wide : obj.elf32 = false) (table : l.placements.val[file.val]? = some r)
    (cell : r.val[sym.st_shndx.val]? = some p)
    (live : 2 < p.out_sec.val)
    (placed : l.outsecs.val[(~~~ p.out_sec).val]? = some out) :
    value l file obj index = ok (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add out.addr p.offset) sym.st_value) := by
  apply assignedAt row nonzero (by omega) (realSection row nonzero ordinary) wide table _ live placed
  simpa only [U16.cast_U32_val_eq] using cell

theorem missingFile (row : obj.symbols.val[index.val]? = some sym)
    (nonzero : sym.st_shndx.val ≠ 0) (ordinary : sym.st_shndx.val < 0xff00)
    (table : l.placements.val[file.val]? = none) :
    value l file obj index = fail .arrayOutOfBounds := by
  simp [value, evaluate, Locals.placed, realSection row nonzero ordinary, Slice.index_usize, row, table,
    Sym.impl.is_undef]

theorem droppedAt {sec : SectionId} (row : obj.symbols.val[index.val]? = some sym)
    (read : ObjectFile.impl.sym_real_section obj index = ok (some sec))
    (table : l.placements.val[file.val]? = some r)
    (cell : r.val[sec.val]? = some p) (dropped : p.out_sec = DROPPED) :
    evaluate l file obj index = ok (0#u64,some (sec,p),true) := by
  simp [evaluate, Locals.placed, frame_label, section_address, read, Slice.index_usize, row, table,
    Sym.impl.is_undef, SHN_UNDEF, SectionId.impl.index, core.slice.Slice.get,
    cell, core.option.Option.is_some_and, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    evaluate.closure.Insts.CoreOpsFunctionFnOnceTuplePairSectionIdShared3PlacementBool.call_once,
    PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq, dropped, DROPPED,
    PlacementTarget.impl.DROPPED, EH_FRAME_SEC, PlacementTarget.impl.EH_FRAME]

theorem discarded (row : obj.symbols.val[index.val]? = some sym)
    (nonzero : sym.st_shndx.val ≠ 0) (ordinary : sym.st_shndx.val < 0xff00)
    (table : l.placements.val[file.val]? = some r)
    (cell : r.val[sym.st_shndx.val]? = some p) (dropped : p.out_sec = DROPPED) :
    value l file obj index = ok 0#u64 := by
  have pos : (UScalar.cast .U32 sym.st_shndx).val = sym.st_shndx.val := U16.cast_U32_val_eq _
  rw [← pos] at cell
  simp only [value,droppedAt row (realSection row nonzero ordinary) table cell dropped,bind_ok]
  rfl

end LinkReference.LocalValue
