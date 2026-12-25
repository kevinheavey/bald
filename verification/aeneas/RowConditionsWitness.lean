import RowConditions
import RowsWitness

/-! The assumptions of `RowConditions` can hold together: files for the variable and the imported function of `RowsWitness`. -/
open Aeneas Aeneas.Std Result
open bald_output_dyn_entry
open PartialLoop (Gives)
open RowConditions (Seat stored)
open RowsWitness DynamicRowsCases
open SystemLink.Stages (LoadedTables Offer Asked)
open SystemLink.SymbolRows (Row stored_exists Numbered)
namespace RowConditionsWitness

theorem just {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-- A file with an empty row and this one. -/
theorem seated (sym : bald_elf_abi.Sym) : ∃ (t : LoadedTables) (rows : List Row) (names : Nat → Option (List Nat)) (text : List Nat),
    Seat t rows names [] 1 sym text ∧ t.view.own = [] ∧ t.view.versions = [] := by
  obtain ⟨t,tables,strings,own,versions⟩ := stored_exists [⟨0,0,0,0,0,0⟩,stored sym] (by simp) (by simp)
  obtain ⟨text,text_⟩ := Option.isSome_iff_exists.1 (strings (UScalar.val (ty := .U32) sym.st_name))
  exact ⟨t,_,_,text,⟨tables,rfl,text_,by simp,by decide⟩,own,versions⟩

theorem first_section : bald_input_types.ObjectFile.sym_real_section object (UScalar.cast .Usize 0#u32) = ok (some 1#u32) := by
  have zero : UScalar.cast .Usize 0#u32 = 0#usize := UScalar.eq_of_val_eq (by simp)
  have here : Slice.index_usize object.symbols 0#usize = ok variable_ := by
    unfold Slice.index_usize
    simp [object,Slice.from_val]
  unfold bald_input_types.ObjectFile.sym_real_section
  rw [zero,here]
  simp [variable_,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_input_types.SectionId.from_u32,lift]
  exact UScalar.eq_of_val_eq rfl

/-- Relaxation removes nothing. -/
theorem whole (s : bald_input_types.InputSectionId) : bald_layout_placement.Deletions.remap_size record.layout.relocations.deletions s 0#u64 8#u64 = ok 8#u64 := by
  unfold bald_layout_placement.Deletions.remap_size bald_layout_placement.Deletions.remap
  have sum_ : U64.checked_add 0#u64 8#u64 = some 8#u64 := by decide
  have last : core.num.U64.saturating_sub 8#u64 0#u64 = 8#u64 := by decide
  simp [record,base,bald_layout_placement.RelaxedOffset.get,lift,sum_,last,std.collections.hash.map.HashMap.is_empty]

/-- The variable is exported with its size of 8 bytes. -/
theorem variable_offered : Gives (Records.entry record 0#u32 0#u32) fun x => ∀ sym, x = .Ok sym →
    ∃ (t : LoadedTables) (o : Offer), o.size = 8 ∧ o.binding = 1 ∧ o.moves = true ∧ t.offers o 1 = true := by
  intro x ran sym eq
  obtain ⟨t,rows,names,text,seat,own,versions⟩ := seated sym
  let o : Offer := ⟨text,none,1,0,1,8,false,(DynamicRows.home record 0#u32 variable_).val,true,false⟩
  refine ⟨t,o,rfl,rfl,rfl,RowConditions.defined_offers record 0#u32 0#u32 _ (plain _) rfl rfl rfl rfl (by decide) (no_alias _) (by decide) ?_ x ran sym eq o seat ?_ ?_ rfl rfl rfl rfl ?_⟩
  · intro n mem
    have : n ∈ [1#u16] := by simpa [record,Slice.from_val] using mem
    rw [List.mem_singleton.mp this]; decide
  · intro n part places p size a b c d e
    obtain rfl : UScalar.cast .Usize 0#u32 = n := by simpa [bald_input_types.SymbolId.index] using a
    obtain rfl : (1#u32 : Std.U32) = part := by
      have here : bald_input_types.ObjectFile.sym_real_section object (UScalar.cast .Usize 0#u32) = ok (some 1#u32) := first_section
      simpa [here] using b
    obtain rfl := Option.some.inj c
    obtain rfl := Option.some.inj d
    refine ⟨by decide,?_⟩
    have same : (8#u64 : Std.U64) = size := just ((whole _).symm.trans e)
    rw [← same]; rfl
  · show 1 = RowConditions.binding false 0 1
    decide
  · simp [Numbered,o,own,versions]

/-- The function of the other library is asked for. -/
theorem import_asked : Gives (Records.entry record 2#u32 0#u32) fun x => ∀ sym, x = .Ok sym → ∃ (t : LoadedTables) (o : Asked), o.optional = false ∧ t.asks o 1 = true := by
  intro x ran sym eq
  obtain ⟨t,rows,names,text,seat,own,versions⟩ := seated sym
  exact ⟨t,⟨text,none,false,sym.st_value.val,false⟩,rfl,
    RowConditions.imported_asks record 2#u32 0#u32 _ (plain _) rfl rfl rfl (by simp [anyGlobal]) (by decide) rfl x ran sym eq _ seat rfl rfl (by simp [versions])
      fun _ => ⟨by decide,by simp [RowConditions.Shown]⟩⟩

theorem no_script : Records.script record 3#u32 = ok none := by
  unfold Records.script bald_resolve_types.Resolution.script_symbol
  simp [alloc.vec.Vec.is_empty,record,base,core.option.Option.map]

theorem ordinary : Records.linker_binding record 3#u32 { anyGlobal with «def» := .LinkerDefined } = ok 1#u8 := by
  have empty : (alloc.vec.Vec.deref record.resolution.rejected_symbols).val = [] := Slice.from_val _ _
  refine LinkerRows.binding_is record 3#u32 _ ?_
  unfold bald_resolve_types.RejectedSymbols.get
  simp [core.slice.Slice.first,empty,core.option.Option.and_then]

/-- The symbol of the linker is exported without a type or size. -/
theorem linker_offered : Gives (Records.entry record 3#u32 0#u32) fun x => ∀ sym, x = .Ok sym →
    ∃ (t : LoadedTables) (o : Offer), o.kind = 0 ∧ o.binding = 1 ∧ t.offers o 1 = true := by
  intro x ran sym eq
  obtain ⟨t,rows,names,text,seat,own,versions⟩ := seated sym
  obtain ⟨aliases,resolver,script,asked,script_,-,-,value_,-⟩ := LinkerRows.linked record 3#u32 0#u32 _ (plain _) rfl rfl x ran sym eq
  obtain rfl := just (no_script.symm.trans script_)
  let o : Offer := ⟨text,none,1,0,0,0,false,(LinkerRows.shown record 3#u32 none resolver).val,false,false⟩
  refine ⟨t,o,rfl,rfl,RowConditions.linker_offers record 3#u32 0#u32 _ (plain _) rfl rfl x ran sym eq o seat ?_ rfl ?_ rfl ?_⟩
  · intro b b_
    obtain rfl := just (ordinary.symm.trans b_)
    exact ⟨rfl,by decide⟩
  · intro aliases' resolver' script' asked' script_'
    obtain rfl := just (no_script.symm.trans script_')
    obtain ⟨-,rfl⟩ := Prod.mk.inj (just (asked.symm.trans asked'))
    refine ⟨fun k k_ => ?_,rfl,fun n place => ⟨fun zero => ?_,(fun h => by cases h),(fun h => by cases h)⟩⟩
    · obtain ⟨_,-,is⟩ := LinkerRows.type_is record 3#u32 _ none resolver (fun _ _ _ => rfl) k k_
      obtain rfl : k = 0#u8 := by simpa [show LinkerRows.given record 3#u32 = none from rfl] using is
      exact ⟨rfl,by decide⟩
    · obtain ⟨i,found⟩ := PlacedSection.numbered record (by simp [record,Slice.from_val]) 3#u32 _ no_marker pointer none _ _ n place zero
      exact all_defined i found
  · simp [Numbered,o,own,versions]

#print axioms variable_offered
#print axioms linker_offered
#print axioms import_asked
end RowConditionsWitness
