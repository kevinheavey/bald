import ScriptGcRoots

/-! The GNU call at bald-elf-finish-resolution/src/resolution.rs:471.
The input is the resolution after unbracketing, with the caller's files
and discard rows. Equality of the whole returned resolution also covers
file_globals, values, the name index and every unvisited global. -/
open Aeneas Aeneas.Std Result
namespace bald_script_gc_roots.DriverAliasState
open bald_input_types bald_resolve_types

variable {σ : Type} [Foreign σ]

abbrev Discarded := Slice (Option (alloc.vec.Vec Bool))

/-- Direct ELF symbol references with ordinary section numbers.
A missing per-file bitmap means every section in that file survives. -/
def Retained (r : Resolution (σ := σ)) (files : Slice (ObjectFile (σ := σ)))
    (discarded : Discarded) (id : GlobalId) : Prop :=
  ∃ g ref obj sym row,
    r.globals.val[id.val]? = some g ∧ g.def = .Section ref ∧
    files.val[ref.file.val]? = some obj ∧ obj.symbols.val[ref.sym.val]? = some sym ∧
    sym.st_shndx.val ≠ 0 ∧ sym.st_shndx.val < 0xff00 ∧
    discarded.val[ref.file.val]? = some row ∧
    ∀ bits, row = some bits → bits.val[sym.st_shndx.val]? = some false

theorem ordinary_section (obj : ObjectFile (σ := σ)) (i : Std.Usize) (s : bald_elf_abi.Sym)
    (at_ : obj.symbols.val[i.val]? = some s)
    (nz : s.st_shndx.val ≠ 0) (lo : s.st_shndx.val < 0xff00) :
    obj.sym_real_section i = ok (some (UScalar.cast .U32 s.st_shndx)) := by
  have read : Slice.index_usize obj.symbols i = ok s := by simp [Slice.index_usize,at_]
  have ne : (s.st_shndx != 0#u16) = true := by simpa using fun h => nz (by rw [h])
  have lt : s.st_shndx < 65280#u16 := lo
  simp only [ObjectFile.sym_real_section,read,bind_ok,bald_elf_types.SHN_UNDEF,
    bald_elf_types.SHN_LORESERVE,ne,lt,ite_true,lift,SectionId.from_u32]

#print axioms ordinary_section
end bald_script_gc_roots.DriverAliasState
