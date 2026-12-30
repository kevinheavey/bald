import SeatedRows
import RowConditionsExample

/-! One symbol for each rule of `SeatedRows` that `SelectedWitness` has no symbol for: an undefined reference, two common symbols, an indirect function and a symbol of the linker.
The records are those of `RowConditionsExample`. -/
open Aeneas Aeneas.Std Result
open bald_output_dyn_entry
open WrittenSymbols (Tables)
open RowsWitness DynamicRowsCases RowConditionsWitness
open SystemLink.Stages (LoadedTables Offer Asked)
open SystemLink.SymbolRows (Numbered stored_exists)
open SeatedRows
namespace SelectedExamples
set_option maxRecDepth 8192

/-- Layout's tables for a file with this symbol and no versions. -/
def lone (g : Std.U32) : Tables := { ExportTable.small with dynsyms := .from [g] (by simp; scalar_tac), name_offsets := .from [0#u32] (by simp; scalar_tac), versym := .from [] (by simp) }

theorem unversioned (g : Std.U32) : (lone g).versym.val.map (·.val) = [] := by simp [lone]
theorem no_version (g : Std.U32) : version (lone g) 0 = none := by simp [version,lone]

theorem file : ∃ t : LoadedTables, t.view.own = [] ∧ t.view.versions = [] := by
  obtain ⟨t,-,-,rest⟩ := stored_exists [⟨0,0,0,0,0,0⟩] (by simp) (by simp)
  exact ⟨t,rest⟩

theorem undefined_selected : ∃ (t : LoadedTables) (o : Asked), o.optional = true ∧ AtSymbol wide (lone 1#u32) [[]] t 0 [] (fun i => t.asks o i = true) := by
  obtain ⟨t,-,versions⟩ := file
  let o : Asked := ⟨[],none,true,0,false⟩
  refine ⟨t,o,rfl,selected_undefined (o := o) (id := 1#u32) ⟨rfl,rfl,⟨rfl,rfl,rfl⟩,rfl⟩ (.inl rfl) (by decide) ?_ rfl (by simp [versions,o])⟩
  intro strong is
  have : ok none = ok strong := is
  rw [← just this]; rfl

theorem common_selected : ∃ (t : LoadedTables) (o : Offer), o.value = 4096 ∧ AtSymbol RowConditionsExample.more (lone 0#u32) [[]] t 0 [] (fun i => t.offers o i = true) := by
  obtain ⟨t,own,versions⟩ := file
  let o : Offer := ⟨[],none,1,0,1,8,false,4096,true,false⟩
  refine ⟨t,o,rfl,selected_common (o := o) (id := 0#u32) ⟨rfl,rfl,⟨rfl,rfl,rfl⟩,rfl⟩ rfl (by rw [bald_resolve_types.TLS_COMMON]; rfl) (by decide) (by decide) rfl ?_ rfl rfl rfl rfl ?_⟩
  · intro kind is
    have none_ : (0#u8 : Std.U8) &&& 4#u8 = 0#u8 := by decide
    simp [bald_resolve_types.Global.common_type,bald_resolve_types.TLS_COMMON,anyGlobal,RowConditionsExample.more,record,base,lift,none_,bald_elf_types.STT_OBJECT] at is
    subst is
    exact ⟨rfl,by decide⟩
  · simp [Numbered,o,own,versions,unversioned]

theorem thread_selected : ∃ (t : LoadedTables) (o : Offer), o.value = 16 ∧ AtSymbol RowConditionsExample.more (lone 1#u32) [[]] t 0 [] (fun i => t.offers o i = true) := by
  obtain ⟨t,own,versions⟩ := file
  let o : Offer := ⟨[],none,1,0,6,4,false,16,true,false⟩
  refine ⟨t,o,rfl,selected_thread (o := o) (id := 1#u32) ⟨rfl,rfl,⟨rfl,rfl,rfl⟩,rfl⟩ rfl (by simp only [bald_resolve_types.TLS_COMMON]; decide) ?_ ?_ rfl rfl rfl rfl rfl ?_⟩
  · intro n mem
    have : n ∈ [1#u16] := by simpa [RowConditionsExample.more,record,Slice.from_val] using mem
    rw [List.mem_singleton.mp this]; decide
  · exact ⟨{ anySection with addr := 4096#u64, size := 64#u64, flags := 1026#u64 },by simp [RowConditionsExample.more],by decide,by decide,by decide,by decide⟩
  · simp [Numbered,o,own,versions,unversioned]

theorem indirect_selected : ∃ (t : LoadedTables) (o : Offer), o.kind = 10 ∧ AtSymbol record (lone 1#u32) [[]] t 0 [] (fun i => t.offers o i = true) := by
  obtain ⟨t,own,versions⟩ := file
  let o : Offer := ⟨[],none,1,0,10,4,true,4112,true,false⟩
  refine ⟨t,o,rfl,selected_section (o := o) (id := 1#u32) ⟨rfl,rfl,plain _,rfl⟩ rfl rfl rfl (no_alias _) (by decide) ?_ ?_ ?_ rfl rfl (fun no => absurd (by decide) no) (fun _ => ⟨?_,rfl,?_,?_⟩) ?_⟩
  · intro n mem
    have : n ∈ [1#u16] := by simpa [record,Slice.from_val] using mem
    rw [List.mem_singleton.mp this]; decide
  · intro n part places p size a b c d e
    obtain rfl : UScalar.cast .Usize 1#u32 = n := by simpa [bald_input_types.SymbolId.index] using a
    obtain rfl : (1#u32 : Std.U32) = part := by simpa [RowConditionsExample.second_section] using b
    obtain rfl := Option.some.inj c
    obtain rfl := Option.some.inj d
    refine ⟨by decide,?_⟩
    have same : (4#u64 : Std.U64) = size := just ((RowConditionsExample.all_of_it _).symm.trans e)
    rw [← same]; rfl
  · show 1 = RowConditions.binding false 0 1
    decide
  · intro e mem
    have : e ∈ [((4096#u64,8192#u64,1#u16) : Std.U64 × Std.U64 × Std.U16)] := by simpa [record,Slice.from_val] using mem
    rw [List.mem_singleton.mp this]; decide
  · intro resolver at_
    exact .inl ⟨(RowConditionsExample.resolver_there _ at_).symm,rfl⟩
  · intro place sym ran
    obtain ⟨_,_,resolver,at_,row,_⟩ := (IndirectRows.indirect record 1#u32 place _ (plain _) rfl rfl rfl rfl (by decide) (no_alias _)) _ ran sym rfl
    have there := RowConditionsExample.resolver_there _ at_
    obtain ⟨_,_,_,_,-,-,-,here | ⟨here,no,-⟩⟩ := row.either
    · rw [here.1]; exact there
    · refine absurd (UScalar.eq_of_val_eq ?_) no
      rw [here,there]; rfl
  · simp [Numbered,o,own,versions,unversioned]

theorem linker_selected : ∃ (t : LoadedTables) (o : Offer), o.kind = 0 ∧ AtSymbol record (lone 3#u32) [[]] t 0 [] (fun i => t.offers o i = true) := by
  obtain ⟨t,own,versions⟩ := file
  by_cases some_ : ∃ aliases resolver, Records.resolvers record 3#u32 { anyGlobal with «def» := .LinkerDefined } = ok (aliases,resolver)
  · obtain ⟨aliases,resolver,asked⟩ := some_
    let o : Offer := ⟨[],none,1,0,0,0,false,(LinkerRows.shown record 3#u32 none resolver).val,false,false⟩
    refine ⟨t,o,rfl,selected_linker (o := o) (id := 3#u32) ⟨rfl,rfl,plain _,rfl⟩ rfl ?_ rfl ?_ rfl ?_⟩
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
    · simp [Numbered,o,own,versions,unversioned]
  · let o : Offer := ⟨[],none,1,0,0,0,false,0,false,false⟩
    refine ⟨t,o,rfl,selected_linker (o := o) (id := 3#u32) ⟨rfl,rfl,plain _,rfl⟩ rfl ?_ rfl (fun a r _ asked _ => absurd ⟨a,r,asked⟩ some_) rfl ?_⟩
    · intro b b_
      obtain rfl := just (ordinary.symm.trans b_)
      exact ⟨rfl,by decide⟩
    · simp [Numbered,o,own,versions,unversioned]

#print axioms undefined_selected
#print axioms common_selected
#print axioms thread_selected
#print axioms indirect_selected
#print axioms linker_selected
end SelectedExamples
