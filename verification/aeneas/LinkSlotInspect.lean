import LinkSlotRefines

/-! Inspect the physical symbol and placement rows used at address
zero. A missing section placement and an explicit dropped placement
are separate outcomes of the translated lookup. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types Slots.bald_resolve_types Slots.bald_layout_placement
namespace LinkReference.Slots
set_option maxRecDepth 16384
set_option maxHeartbeats 5500000

variable {c : FileSymbolContext} {obj : ObjectFile} {f i : Std.Usize}
    {d : InputSymbolId} {s : Slots.bald_elf_abi.Sym}

structure Inspect (c : FileSymbolContext) (obj : ObjectFile) (f i : Std.Usize) : Prop where
  row : ∃ sym, obj.symbols.val[i.val]? = some sym ∧ sym.st_shndx ≠ 65535#u16
  file : f.val < c.layout.sections.placements.val.length

theorem section_read {obj : ObjectFile} (hit : obj.symbols.val[i.val]? = some s)
    (plain : s.st_shndx ≠ 65535#u16) :
    ∃ result, ObjectFile.impl.sym_real_section obj i = ok result := by
  simp only [ObjectFile.impl.sym_real_section,Slice.index_usize,Slice.getElem?_Usize_eq,hit,bind_ok,
    bald_elf_types.SHN_XINDEX,ite_eq_right plain]
  split_ifs <;> simp [lift,SectionId.impl.from_u32]

theorem Inspect.winner (a : Inspect c obj (index d.file) (index d.sym))
    (found : c.files.val[(index d.file).val]? = some obj) (file : Std.Usize)
    (ref : ObjectFile) (sym : Std.Usize) :
    ∃ dropped, discarded_global c ref file sym (.Section d) = ok dropped := by
  obtain ⟨_,hit,plain⟩ := a.row
  obtain ⟨_ | sec,read⟩ := section_read hit plain
  · simp [index] at found read
    simp [discarded_global,FileId.impl.index,SymbolId.impl.index,Slice.index_usize,found,read]
  · exact ⟨_,placement found read (List.getElem?_eq_getElem a.file)⟩

/-- A missing global has no defining file to inspect. Rust checks
the referring symbol and its own placement row. -/
theorem weak_placement {sec : SectionId} {row : Slice Placement}
    (read : ObjectFile.impl.sym_real_section obj i = ok (some sec))
    (table : c.layout.sections.placements.val[f.val]? = some row) :
    discarded_global c obj f i .WeakUndef =
      ok (row.val[(index sec).val]?.any fun p => decide (p.out_sec = 0#u32)) := by
  simp [discarded_global,read,alloc.vec.Vec.index_usize,table,SectionId.impl.index,core.slice.Slice.get]
  cases row.val[sec.val]? <;> simp [PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,
    DROPPED,PlacementTarget.impl.DROPPED]

theorem Inspect.weak (a : Inspect c obj f i) :
    ∃ dropped, discarded_global c obj f i .WeakUndef = ok dropped := by
  obtain ⟨_,hit,plain⟩ := a.row
  obtain ⟨_ | sec,read⟩ := section_read hit plain
  · simp [discarded_global,read]
  · exact ⟨_,weak_placement read (List.getElem?_eq_getElem a.file)⟩

end LinkReference.Slots
