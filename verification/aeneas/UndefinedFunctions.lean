import ArmedRecords

/-! The functions that unwind records keep where the file itself leaves the function's symbol undefined, as GNU ld does. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open bald_input_types (InputSectionId SymbolId)
open PartialLoop ArmedRecords
namespace UndefinedFunctions
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The symbol is not one of the file's own, and the file leaves it undefined. -/
def Outside (object : bald_input_types.ObjectFile) (i : Nat) : Prop :=
  object.first_global.val ≤ i ∧ ∃ s, object.symbols.val[i]? = some s ∧ s.st_shndx.val = 0

open Classical in
/-- What a record keeps for itself: the section that its function's symbol leads to. -/
noncomputable def kept (object : bald_input_types.ObjectFile) (look : Std.U32 → Option InputSectionId) (r : Std.U32 × List Std.U32) :
    Option InputSectionId :=
  if Outside object r.1.val then look r.1 else none

private theorem undefined (s : bald_elf_abi.Sym) : bald_elf_abi.Sym.is_undef s = ok (decide (s.st_shndx.val = 0)) := by
  unfold bald_elf_abi.Sym.is_undef
  by_cases h : s.st_shndx.val = 0
  · simp [show s.st_shndx = 0#u16 from UScalar.eq_of_val_eq (by simpa using h),bald_elf_abi.SHN_UNDEF]
  · simp [h,bald_elf_abi.SHN_UNDEF]

/-- The sections come in the order of the records, and nothing else is found. -/
theorem undefined_exact (casts : Casts (σ := σ)) {F : Type} (call : core.ops.function.Fn F SymbolId (Option InputSectionId)) (section_of : F)
    (look : Std.U32 → Option InputSectionId) (reads : ∀ s o, call.call section_of s = ok o → o = look s)
    (object : bald_input_types.ObjectFile) (ws : Slice Std.U32) :
    Gives (bald_gc_unwind.roots.undefined_functions (σ := σ) call object ⟨ws⟩ section_of) fun found =>
      found.val = (parse ws.val).filterMap (kept object look) := by
  unfold bald_gc_unwind.roots.undefined_functions bald_gc_unwind.roots.undefined_functions_loop
  refine .loops (fun x => x.1.val ++ (parse x.2.words.val).filterMap (kept object look) = (parse ws.val).filterMap (kept object look))
    (fun x here => ?_) (by simp)
  obtain ⟨found,⟨left⟩⟩ := x
  dsimp only at here
  unfold bald_gc_unwind.roots.undefined_functions_loop.body
  refine .step fun r next => ?_
  have one := read_exact casts left _ next
  obtain ⟨o,rest⟩ := r
  cases o with
  | none => exact .ret (by simpa [show parse left.val = [] from one] using here)
  | some p =>
    obtain ⟨symbol,names⟩ := p
    change Std.U32 at symbol
    obtain ⟨one,_⟩ := one
    dsimp only at one
    rw [one,List.filterMap_cons] at here
    have wide : (UScalar.cast .Usize symbol : Std.Usize).val = symbol.val := by simp
    simp only [uncurry,bald_input_types.SymbolId.index,bind_ok,ge_iff_le,UScalar.le_equiv,wide]
    by_cases global : object.first_global.val ≤ symbol.val
    · simp only [global,ite_true]
      refine .step fun s load => ?_
      have at_ : object.symbols.val[symbol.val]? = some s := by
        unfold Slice.index_usize at load
        split at load
        · simp at load
        · rename_i y eq
          have eq : object.symbols.val[(UScalar.cast .Usize symbol : Std.Usize).val]? = some y := eq
          rw [← ok_injective load,← wide]; exact eq
      rw [undefined,bind_ok]
      by_cases out : s.st_shndx.val = 0
      · have is : kept object look (symbol,names.val) = look symbol := ite_eq_left ⟨global,s,at_,out⟩
        rw [is] at here
        simp only [out,decide_true,ite_true]
        refine .step fun o asked => ?_
        obtain rfl := reads _ _ asked
        cases h : look symbol with
        | none => rw [h] at here; exact .ret here
        | some n => rw [h] at here; exact .step fun w more => .ret (by simpa [pushed w more] using here)
      · have is : kept object look (symbol,names.val) = none := ite_eq_right fun ⟨_,t,same,zero⟩ => out (by
          rw [at_] at same; exact Option.some.inj same ▸ zero)
        rw [is] at here
        simp only [out,decide_false,Bool.false_eq_true,ite_false]
        exact .ret here
    · have is : kept object look (symbol,names.val) = none := ite_eq_right fun h => global h.1
      simp only [global,ite_false]
      rw [is] at here
      exact .ret here

#print axioms undefined_exact
end UndefinedFunctions
