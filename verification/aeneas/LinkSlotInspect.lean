import LinkSlotRefines
import LinkTargetExtended

/-! Inspect the physical symbol and placement rows used at address
zero. A missing section placement and an explicit dropped placement
are separate outcomes of the translated lookup. -/
open Aeneas Aeneas.Std Result
open Relr.Extracted.Reader
open Slots Slots.bald_input_types Slots.bald_resolve_types Slots.bald_layout_placement
namespace LinkReference.Slots
set_option maxRecDepth 16384
set_option maxHeartbeats 5500000

variable {c : FileSymbolContext} {obj : ObjectFile} {f i : Std.Usize}
    {d : InputSymbolId} {s : Slots.bald_elf_abi.Sym}

structure Inspect (c : FileSymbolContext) (obj : ObjectFile) (f i : Std.Usize) : Prop where
  row : ∃ sym, obj.symbols.val[i.val]? = some sym ∧
    ∃ sec, Binding.SectionField obj.shndx_ext i.val sym.st_shndx.val sec
  file : f.val < c.layout.sections.placements.val.length

/-- The reference keeps the absolute and COMMON tags above all
physical section numbers. A 32-bit index equal to any of these tags
still selects a real placement. -/
def sectionId (sec : Nat) : Option SectionId :=
  if sec = 0 ∨ 2^32 ≤ sec then none else some (scalar sec)

theorem section_read {obj : ObjectFile} (hit : obj.symbols.val[i.val]? = some s)
    {sec : Nat} (field : Binding.SectionField obj.shndx_ext i.val s.st_shndx.val sec) :
    ObjectFile.impl.sym_real_section obj i = ok (sectionId sec) := by
  simp only [ObjectFile.impl.sym_real_section,Slice.index_usize,Slice.getElem?_Usize_eq,hit,bind_ok,
    bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX]
  generalize raw : s.st_shndx.val = n at field
  cases field with
  | short _ fit =>
    have lo : s.st_shndx < 65280#u16 := by change s.st_shndx.val < 65280; omega
    have same : UScalar.cast .U32 s.st_shndx = scalar sec := by
      apply UScalar.eq_of_val_eq
      have val : (scalar sec : Std.U32).val = sec :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by change sec < 2^32; omega))
      rw [val]; simp [raw]
    by_cases zero : s.st_shndx = 0#u16
    · subst sec; simp [zero,sectionId]
    · have pos : sec ≠ 0 := by simpa [UScalar.eq_equiv,raw] using zero
      simp [lo,zero,same,sectionId,pos,lift,SectionId.impl.from_u32]; omega
  | absolute =>
    have eq : s.st_shndx = 65521#u16 := UScalar.eq_of_val_eq raw
    rw [eq]; rfl
  | common =>
    have eq : s.st_shndx = 65522#u16 := UScalar.eq_of_val_eq raw
    rw [eq]; rfl
  | largeCommon =>
    have eq : s.st_shndx = 65282#u16 := UScalar.eq_of_val_eq raw
    rw [eq]; rfl
  | extended sec hi fit slot =>
    have eq : s.st_shndx = 65535#u16 := UScalar.eq_of_val_eq raw
    rw [eq]
    simp [slot,sectionId,show sec ≠ 0 by omega,SectionId.impl.from_u32]; omega

theorem Inspect.winner (a : Inspect c obj (index d.file) (index d.sym))
    (found : c.files.val[(index d.file).val]? = some obj) (file : Std.Usize)
    (ref : ObjectFile) (sym : Std.Usize) :
    ∃ dropped, discarded_global c ref file sym (.Section d) = ok dropped := by
  obtain ⟨_,hit,idx,field⟩ := a.row
  have read := section_read hit field
  generalize sectionId idx = result at read
  cases result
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
  obtain ⟨_,hit,idx,field⟩ := a.row
  have read := section_read hit field
  generalize sectionId idx = result at read
  cases result
  · simp [discarded_global,read]
  · exact ⟨_,weak_placement read (List.getElem?_eq_getElem a.file)⟩

end LinkReference.Slots
