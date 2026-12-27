import DriverBindTablesPass

/-! Evaluate the actual exclusion closure of resolve_symbol. A file's
summary bit cannot cause a loss even if the table asks to test every row. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverBindTables
open bald_resolve_walk
open bald_input_parse.DriverProductionCarry (Kept)
variable {σ : Type} [bald_input_parse.Foreign σ] {us : Slice (Object σ)}

abbrev test := resolve_symbol.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once

theorem test_eq {v : WalkFile σ} {id : Std.U32} {s}
    (row : v.sections.val[id.val]? = some s) :
    test v.sections id = ok (s.sh_flags.val.testBit 31) := by
  have wide : (UScalar.cast .Usize id).val = id.val := by simp
  have slot : Slice.index_usize v.sections (UScalar.cast .Usize id) = ok s := by
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp row
    simp [Slice.index_usize,wide,lt]
  simp only [test,resolve_symbol.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once,
    bald_input_types.SectionId.index,slot,lift,bind_ok,ok.injEq]
  have bits : (s.sh_flags &&& bald_elf_types.SHF_EXCLUDE != 0#u64) =
      (s.sh_flags.bv &&& BitVec.twoPow 64 31 != 0#64) := by
    rw [Bool.eq_iff_iff]
    simp only [bald_elf_types.SHF_EXCLUDE,bne_iff_ne,ne_eq,not_iff_not]
    exact ⟨fun h => congrArg UScalar.bv h,fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
  rw [bits,BitVec.and_twoPow]
  change _ = s.sh_flags.bv.toNat.testBit 31
  rw [BitVec.testBit_toNat]
  cases s.sh_flags.bv.getLsbD 31 <;> decide

theorem Pass.exclusion (p : Pass us) {a : Nat} {v id s}
    (file : (walk us).files.val[a]? = some v)
    (row : v.sections.val[(id : Std.U32).val]? = some s) :
    test v.sections id = ok false := by
  rw [test_eq row,p.clear _ (List.mem_of_getElem? file) _ (List.mem_of_getElem? row)]

/-- Consume a translated definition step at the same original file and
symbol numbers. The GNU definition policy is fixed by walk. -/
theorem Pass.first (p : Pass us) (on : bald_resolve_walk.Contents)
    {a j : Std.Usize} {u sym} (file : us.val[a.val]? = some u)
    (slot : u.file.symbols.val[j.val]? = some sym)
    (defined : sym.st_shndx.val ≠ 0) (ordinary : sym.st_shndx.val ≠ 0xfff2)
    (small : j.val < 2^32)
    {g : bald_resolve_types.Global (σ := Kept σ)} (fresh : Holds g start)
    {wrapped id sections notes out}
    (ran : resolve_symbol (walk us).files (walk us).policy (a,walkFile u) j
      (maskOf (walk us) a.val) (on.leaves a.val) wrapped g id sections notes = ok out) :
    ∃ src, out.2.1.def = .Section src ∧ (show Std.U32 from src.file).val = a.val ∧
      (show Std.U32 from src.sym).val = j.val ∧ out.1.isSome = false := by
  obtain ⟨here,_,_,x,at_,rfl,_⟩ := p.definition file slot on
  exact p.empty.firstDefinition p.collected p.published p.clear on rfl here at_
    defined ordinary small fresh ran

#print axioms test_eq
#print axioms Pass.exclusion
#print axioms Pass.first
end LinkReference.Equivalence.DriverBindTables
