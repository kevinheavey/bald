import LinkLocalAbsolute

/-! Totality for an entire local prefix, including unused names and
rows for which no output contribution was allocated. -/
open Aeneas Aeneas.Std Result
open Locals Locals.bald_input_types Locals.bald_layout_placement
open Locals.bald_layout_merge_types Locals.bald_elf_abi
namespace LinkReference.LocalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def Ordinary (ctx : LocalLayout) (p : Placement) :=
  p.out_sec = DROPPED ∨ (2 < p.out_sec.val ∧
    ∃ o, ctx.outsecs.val[(~~~ p.out_sec).val]? = some o)

def Evaluated (l : LocalLayout) (file : Std.Usize) (obj : ObjectFile) (index : Std.Usize) :=
  ∃ v placed dropped, evaluate l file obj index = ok (v,placed,dropped) ∧
    ∀ s p, placed = some (s,p) → p.out_sec ≠ MERGE_SEC

variable {l : LocalLayout} {obj : ObjectFile} {file index : Std.Usize} {sym : Sym}
    {r : Slice Placement}

theorem no_target (row : obj.symbols.val[index.val]? = some sym)
    (abs : sym.st_shndx.val ≠ 65521)
    (read : ObjectFile.impl.sym_real_section obj index = ok none) :
    evaluate l file obj index = ok (0#u64,none,false) := by
  by_cases nz : sym.st_shndx.val = 0 <;>
    simp [evaluate,Locals.placed,without_place,ordinary_address,read,Slice.index_usize,row,Sym.impl.is_undef,SHN_UNDEF,nz,
      core.option.Option.is_none,core.option.Option.is_some_and,Sym.impl.is_abs,SHN_ABS,abs]

theorem no_cell {s : SectionId} (row : obj.symbols.val[index.val]? = some sym)
    (nz : sym.st_shndx.val ≠ 0) (abs : sym.st_shndx.val ≠ 65521)
    (read : ObjectFile.impl.sym_real_section obj index = ok (some s))
    (table : l.placements.val[file.val]? = some (Placements.pack r)) (missing : r.val[s.val]? = none) :
    evaluate l file obj index = ok (0#u64,none,false) := by
  simp [evaluate,Locals.placed,without_place,ordinary_address,read,Slice.index_usize,row,Sym.impl.is_undef,SHN_UNDEF,nz,
    SectionId.impl.index,table,missing,core.option.Option.is_none,
    core.option.Option.is_some_and,Sym.impl.is_abs,SHN_ABS,abs]

/-- The result and flags depend on one row and the output bases.
Other files and the location of the row in the outer table may vary. -/
def OneRow (l : LocalLayout) (r : Slice Placement) (obj : ObjectFile) (index : Std.Usize) :=
  ∃ v placed dropped,
    (∀ (ctx : LocalLayout) (pos : Std.Usize), pos.val ≤ Std.U32.rMax →
      ctx.outsecs = l.outsecs → ctx.placements.val[pos.val]? = some (Placements.pack r) →
      evaluate ctx pos obj index = ok (v,placed,dropped)) ∧
    ∀ s p, placed = some (s,p) → p.out_sec ≠ MERGE_SEC

theorem OneRow.atSlot (h : OneRow l r obj index) (fits : file.val ≤ Std.U32.rMax)
    (table : l.placements.val[file.val]? = some (Placements.pack r)) : Evaluated l file obj index := by
  obtain ⟨v,placed,dropped,run,plain⟩ := h
  exact ⟨v,placed,dropped,run l file fits rfl table,plain⟩

theorem OneRow.same {ctx : LocalLayout} {pos : Std.Usize} (h : OneRow l r obj index)
    (fits : file.val ≤ Std.U32.rMax) (table : l.placements.val[file.val]? = some (Placements.pack r))
    (other : pos.val ≤ Std.U32.rMax) (bases : ctx.outsecs = l.outsecs)
    (atRow : ctx.placements.val[pos.val]? = some (Placements.pack r)) :
    evaluate ctx pos obj index = evaluate l file obj index := by
  obtain ⟨_,_,_,run,_⟩ := h
  exact (run ctx pos other bases atRow).trans (run l file fits rfl table).symm

theorem section_eval {s : SectionId} (row : obj.symbols.val[index.val]? = some sym)
    (nz : sym.st_shndx.val ≠ 0) (abs : sym.st_shndx.val ≠ 65521)
    (read : ObjectFile.impl.sym_real_section obj index = ok (some s))
    (wide : obj.elf32 = false)
    (safe : ∀ (i : Nat) p, r.val[i]? = some p → Ordinary l p) : OneRow l r obj index := by
  cases atCell : r.val[s.val]? with
  | none => exact ⟨_,_,_,fun _ _ _ _ table => no_cell row nz abs read table atCell,by simp⟩
  | some p =>
    rcases safe s.val p atCell with dropped | ⟨live,o,output⟩
    · refine ⟨_,_,_,fun _ _ _ _ table => droppedAt row read table atCell dropped,?_⟩
      rintro _ _ eq
      cases eq
      rw [dropped,DROPPED,PlacementTarget.impl.DROPPED,MERGE_SEC,PlacementTarget.impl.MERGE]
      exact (by decide : 0#u32 ≠ 2#u32)
    · refine ⟨_,_,_,fun _ _ _ bases table =>
        evaluatedAt row nz abs read wide table atCell live (by rw [bases]; exact output),?_⟩
      rintro _ _ eq
      cases eq
      intro merge
      rw [merge,MERGE_SEC,PlacementTarget.impl.MERGE] at live
      exact (by decide : ¬ 2 < (2#u32).val) live

theorem oneRow (row : obj.symbols.val[index.val]? = some sym)
    (wide : obj.elf32 = false) (small : index.val ≤ Std.U32.rMax)
    (escape : sym.st_shndx.val = 0xffff → ∃ s, obj.shndx_ext.val[index.val]? = some s)
    (safe : ∀ (i : Nat) p, r.val[i]? = some p → Ordinary l p) : OneRow l r obj index := by
  by_cases undef : sym.st_shndx.val = 0
  · exact ⟨_,_,_,fun ctx pos _ _ _ => undefined_eval ctx pos row (UScalar.eq_of_val_eq undef),by simp⟩
  by_cases abs : sym.st_shndx.val = 65521
  · exact ⟨_,_,_,fun _ _ fits _ _ => absolute_eval row (UScalar.eq_of_val_eq abs) wide fits small,by simp⟩
  by_cases short : sym.st_shndx.val < 0xff00
  · exact section_eval row undef abs (realSection row undef short) wide safe
  by_cases long : sym.st_shndx.val = 0xffff
  · obtain ⟨s,word⟩ := escape long
    refine section_eval (s := s) row undef abs ?_ wide safe
    have tag : sym.st_shndx = 65535#u16 := UScalar.eq_of_val_eq long
    simp [ObjectFile.impl.sym_real_section,Slice.index_usize,row,tag,word,bald_elf_types.SHN_UNDEF,
      bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX,SectionId.impl.from_u32]
  · refine ⟨_,_,_,fun _ _ _ _ _ => no_target row abs ?_,by simp⟩
    simp [ObjectFile.impl.sym_real_section,Slice.index_usize,row,bald_elf_types.SHN_UNDEF,
      bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX,undef,short,long]

theorem evaluate_all (row : obj.symbols.val[index.val]? = some sym)
    (wide : obj.elf32 = false) (fits : file.val ≤ Std.U32.rMax) (small : index.val ≤ Std.U32.rMax)
    (escape : sym.st_shndx.val = 0xffff → ∃ s, obj.shndx_ext.val[index.val]? = some s)
    (table : l.placements.val[file.val]? = some (Placements.pack r))
    (safe : ∀ (i : Nat) p, r.val[i]? = some p → Ordinary l p) : Evaluated l file obj index :=
  (oneRow row wide small escape safe).atSlot fits table

end LinkReference.LocalValue
