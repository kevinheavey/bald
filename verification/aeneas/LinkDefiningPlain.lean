import LinkDefiningWinner

/-! The nonlocal suffix of a selected ELF64 file contains neither
section symbols nor TLS symbols. The field read at this ordinal can
name a direct or an extended section, even on an unused row. -/
open Aeneas Aeneas.Std Result LinkObjects LinkResolve
open Relr.Elf Relr.Elf.Objects Direct.bald_input_types
open LinkReference.Batch
namespace LinkReference.Defining
set_option maxHeartbeats 4100000
set_option maxRecDepth 16384

variable {idx i : Nat} {b : ByteArray} {f : FileInfo} {o : LinkResolve.Object}
    {sym : Objects.Symbol}

theorem global_fields (read : readInfoAs 8 1 b = .ok f) (decl : Declarations idx b f o)
    (atSym : f.symbols[i]? = some sym) (gl : firstNonlocal f ≤ i) :
    sym.kind ≠ 3 ∧ sym.kind ≠ 6 := by
  have table : f.table ≠ 0 := by
    intro empty
    have := (anonymous_table read empty).1
    have := (Array.getElem?_eq_some_iff.mp atSym).choose
    omega
  have nz : sym.binding ≠ 0 := fun eq =>
    Nat.not_lt_of_ge gl (((decl.partition table).local_iff atSym).mpr eq)
  obtain ⟨ordinary,_⟩ := decl.bounds i sym atSym
  have allowed := (ordinary.resolve_left nz).2
  unfold AllowedType at allowed
  omega

theorem global_symbol (read : readInfoAs 8 1 b = .ok f) (decl : Declarations idx b f o)
    (size : b.size ≤ Std.Usize.max) (gl : firstNonlocal f ≤ i) (inside : i < count f)
    (seed : ObjectFile) :
    ∃ s, (projectFile seed b f).symbols.val[i]? = some s ∧
      (∃ sec, Binding.SectionField (projectFile seed b f).shndx_ext i s.st_shndx.val sec) ∧
      s.st_info &&& 15#u8 ≠ 3#u8 ∧ s.st_info &&& 15#u8 ≠ 6#u8 := by
  have slot := Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside (Nat.min_le_right ..))
  obtain ⟨sectionType,tls⟩ := global_fields read decl slot gl
  obtain ⟨s,bytes,atRow,same,field,_⟩ := Binding.read_projected size read slot
  refine ⟨toSymbol (LocalValue.symbol s),?_,?_,?_,?_⟩
  · simp only [projectFile,Slice.from_val,List.getElem?_map,LocalValue.loaded atRow inside,Option.map_some]
  · exact ⟨_,field.cast⟩
  · intro eq
    exact sectionType (same.header.2.1.symm.trans (congrArg UScalar.val eq))
  · intro eq
    exact tls (same.header.2.1.symm.trans (congrArg UScalar.val eq))

end LinkReference.Defining
