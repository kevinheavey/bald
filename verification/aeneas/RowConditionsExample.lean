import RowConditionsWitness

/-! The other conditions of `RowConditions`, each for one symbol: a copied variable and another name of it, a symbol that nothing defines, common symbols, a fixed value, and
an indirect function. -/
open Aeneas Aeneas.Std Result
open bald_output_dyn_entry
open PartialLoop (Gives)
open RowConditions (Seat stored Shown)
open RowsWitness DynamicRowsCases RowConditionsWitness
open SystemLink.Stages (LoadedTables Offer Asked Copied)
open SystemLink.SymbolRows (Row Numbered tag)
namespace RowConditionsExample
set_option maxRecDepth 8192

local macro "few" "[" xs:term,* "]" : term => `(Slice.from [$xs,*] (by simp; scalar_tac))
local macro "many" "[" xs:term,* "]" : term => `(alloc.vec.Vec.from [$xs,*] (by simp; scalar_tac))

/-- A common symbol of 8 bytes, a thread-local one of 4 and the number 7. The section is thread-local. -/
def more : Records (σ := World) := { record with
  common_shndx := 1#u16
  resolution := { record.resolution with
    globals := many [{ anyGlobal with «def» := .Common 8#u64 8#u64 },{ anyGlobal with «def» := .Common 4#u64 4#u64, tls := bald_resolve_types.TLS_COMMON },
      { anyGlobal with «def» := .Absolute 7#u64 2#u64 1#u8 false }]
    values := many [4096#u64,4112#u64,0#u64] }
  layout := { record.layout with
    synthetic := { record.layout.synthetic with tls := some ⟨4096#u64,4096#u64,0#u64,64#u64,64#u64,16#u64⟩ }
    sections := { record.layout.sections with outsecs := many [{ anySection with addr := 4096#u64, size := 64#u64, flags := 1026#u64 }] } } }

def seen (r : Records (σ := World)) (gidx : bald_input_types.GlobalId) : Option (List Nat) :=
  match (Records.entry r gidx 0#u32).match with
  | .ok (.Ok s) => some [s.st_name.val,s.st_info.val,s.st_other.val,s.st_shndx.val,s.st_value.val,s.st_size.val]
  | _ => none

-- Bald's code gives these rows.
#guard seen wide 0#u32 = some [0,17,0,1,8192,4]
#guard seen wide 1#u32 = some [0,32,0,0,0,0]
#guard seen more 0#u32 = some [0,17,0,1,4096,8]
#guard seen more 1#u32 = some [0,22,0,1,16,4]
#guard seen more 2#u32 = some [0,17,0,65521,7,2]

/-- The common symbol is exported as a variable of 8 bytes that moves with the library. -/
theorem common_offered : Gives (Records.entry more 0#u32 0#u32) fun x => ∀ sym, x = .Ok sym →
    ∃ (t : LoadedTables) (o : Offer), o.kind = 1 ∧ o.size = 8 ∧ o.value = 4096 ∧ o.moves = true ∧ t.offers o 1 = true := by
  intro x ran sym eq
  obtain ⟨t,rows,names,text,seat,own,versions⟩ := seated sym
  let o : Offer := ⟨text,none,1,0,1,8,false,4096,true,false⟩
  refine ⟨t,o,rfl,rfl,rfl,rfl,RowConditions.common_offers more 0#u32 0#u32 _ ⟨rfl,rfl,rfl⟩ rfl rfl (by rw [bald_resolve_types.TLS_COMMON]; rfl) (by decide) (by decide) x ran sym eq o seat rfl ?_ rfl rfl rfl rfl ?_⟩
  · intro kind is
    have none_ : (0#u8 : Std.U8) &&& 4#u8 = 0#u8 := by decide
    simp [bald_resolve_types.Global.common_type,bald_resolve_types.TLS_COMMON,anyGlobal,more,record,base,lift,none_,bald_elf_types.STT_OBJECT] at is
    subst is
    exact ⟨rfl,by decide⟩
  · simp [Numbered,o,own,versions]

/-- The thread-local one is at 16 in the block of each thread. -/
theorem thread_common_offered : Gives (Records.entry more 1#u32 0#u32) fun x => ∀ sym, x = .Ok sym →
    ∃ (t : LoadedTables) (o : Offer), o.kind = 6 ∧ o.size = 4 ∧ o.value = 16 ∧ t.offers o 1 = true := by
  intro x ran sym eq
  obtain ⟨t,rows,names,text,seat,own,versions⟩ := seated sym
  let o : Offer := ⟨text,none,1,0,6,4,false,16,true,false⟩
  refine ⟨t,o,rfl,rfl,rfl,RowConditions.thread_common_offers more 1#u32 0#u32 _ ⟨rfl,rfl,rfl⟩ rfl rfl (by simp only [bald_resolve_types.TLS_COMMON]; decide) ?_ ?_ x ran sym eq o seat rfl rfl rfl rfl rfl ?_⟩
  · intro n mem
    have : n ∈ [1#u16] := by simpa [more,record,Slice.from_val] using mem
    rw [List.mem_singleton.mp this]; decide
  · exact ⟨{ anySection with addr := 4096#u64, size := 64#u64, flags := 1026#u64 },by simp [more],by decide,by decide,by decide,by decide⟩
  · simp [Numbered,o,own,versions]

/-- The number stays 7 wherever the library goes. -/
theorem fixed_offered : Gives (Records.entry more 2#u32 0#u32) fun x => ∀ sym, x = .Ok sym →
    ∃ (t : LoadedTables) (o : Offer), o.value = 7 ∧ o.fixed = true ∧ t.offers o 1 = true := by
  intro x ran sym eq
  obtain ⟨t,rows,names,text,seat,own,versions⟩ := seated sym
  let o : Offer := ⟨text,none,1,0,1,2,false,7,false,true⟩
  refine ⟨t,o,rfl,rfl,RowConditions.fixed_offers more 2#u32 0#u32 _ ⟨rfl,rfl,rfl⟩ rfl rfl (by decide) x ran sym eq o seat rfl rfl rfl rfl rfl rfl ?_⟩
  simp [Numbered,o,own,versions]

/-- The program can do without the symbol that nothing defines. -/
theorem undefined_asked : Gives (Records.entry wide 1#u32 0#u32) fun x => ∀ sym, x = .Ok sym → ∃ (t : LoadedTables) (o : Asked), o.optional = true ∧ t.asks o 1 = true := by
  intro x ran sym eq
  obtain ⟨t,rows,names,text,seat,own,versions⟩ := seated sym
  refine ⟨t,⟨text,none,true,0,false⟩,rfl,RowConditions.undefined_asks wide 1#u32 0#u32 _ ⟨rfl,rfl,rfl⟩ rfl (.inl rfl) (by decide) x ran sym eq _ seat ?_ rfl (by simp [versions])⟩
  intro strong is
  have : ok none = ok strong := is
  rw [← just this]; rfl

/-- The library's variable is at its copy. -/
theorem copy_right : Gives (Records.entry wide 0#u32 0#u32) fun x => ∀ sym, x = .Ok sym → ∃ (t : LoadedTables) (o : Copied), o.value = 8192 ∧ o.size = 4 ∧ t.copies o 1 = true := by
  intro x ran sym eq
  obtain ⟨t,rows,names,text,seat,own,versions⟩ := seated sym
  exact ⟨t,⟨text,none,false,1,4,8192⟩,rfl,rfl,RowConditions.copied_holds wide 0#u32 0#u32 _ ⟨rfl,rfl,rfl⟩ rfl rfl (place := 8192#u64) (index := 1#u16) (own := false)
    (by simp [DynamicRows.find,wide]) (by decide) (by simp [anyGlobal]) (by decide) (by decide) x ran sym eq _ seat rfl rfl rfl (by simp [versions]) (by simp [own,tag])
      (fun _ => .inl rfl) (by simp [Shown])⟩

/-- Another name of the variable. -/
def other : bald_layout_types.CopyAlias := ⟨0#u32,0#u32,2#u32,1#u8,false,false,4#u64⟩
def copied : bald_layout_types.DynamicMetadata := { wide.dynamic with copies := many [⟨0#u32,false,false,false,8192#u64⟩] }
#guard (match (alias_symbol other copied wide.copy_addresses).match with | .ok (.Ok s) => some (s.st_info.val,s.st_shndx.val,s.st_value.val,s.st_size.val) | _ => none) = some (17,1,8192,4)

theorem alias_right : Gives (alias_symbol other copied wide.copy_addresses) fun x => ∀ sym, x = .Ok sym →
    ∃ (t : LoadedTables) (o : Copied), o.value = 8192 ∧ o.size = 4 ∧ t.copies o 1 = true := by
  intro x ran sym eq
  obtain ⟨t,rows,names,text,seat,own,versions⟩ := seated sym
  refine ⟨t,⟨text,none,false,1,4,8192⟩,rfl,rfl,RowConditions.aliased_holds other copied wide.copy_addresses (by decide) ?_ x ran sym eq _ seat rfl rfl ?_ (by simp [versions]) (by simp [own,tag])
      (fun _ => .inl rfl) (by simp [Shown])⟩
  · intro copy at_ index weak found
    have : copy = 0#u32 ∧ index = 1#u16 := by
      simp only [DynamicRows.find,wide] at found
      by_cases zero : copy = 0#u32 <;> simp [zero] at found
      exact ⟨zero,found.2.1.symm⟩
    rw [this.2]; decide
  · intro copy at_ index weak here found
    have : copy = ⟨0#u32,false,false,false,8192#u64⟩ := by simpa [copied,other] using here.symm
    subst this
    simp [DynamicRows.find,wide] at found
    rw [← found.1]
    rfl

/-- Relaxation removes nothing from the resolver's section. -/
theorem kept : bald_layout_placement.Deletions.remap record.layout.relocations.deletions ⟨0#u32,1#u32⟩ 16#u64 = ok 16#u64 := by
  unfold bald_layout_placement.Deletions.remap
  simp [record,base,std.collections.hash.map.HashMap.is_empty]
theorem all_of_it (s : bald_input_types.InputSectionId) : bald_layout_placement.Deletions.remap_size record.layout.relocations.deletions s 16#u64 4#u64 = ok 4#u64 := by
  unfold bald_layout_placement.Deletions.remap_size bald_layout_placement.Deletions.remap
  have sum_ : U64.checked_add 16#u64 4#u64 = some 20#u64 := by decide
  have last : core.num.U64.saturating_sub 20#u64 16#u64 = 4#u64 := by decide
  simp [record,base,bald_layout_placement.RelaxedOffset.get,lift,sum_,last,std.collections.hash.map.HashMap.is_empty]

theorem second_section : bald_input_types.ObjectFile.sym_real_section object (UScalar.cast .Usize 1#u32) = ok (some 1#u32) := by
  have one : UScalar.cast .Usize 1#u32 = 1#usize := UScalar.eq_of_val_eq (by simp)
  have here : Slice.index_usize object.symbols 1#usize = ok function := by
    unfold Slice.index_usize
    simp [object,Slice.from_val]
  unfold bald_input_types.ObjectFile.sym_real_section
  rw [one,here]
  simp [function,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_input_types.SectionId.from_u32,lift]
  exact UScalar.eq_of_val_eq rfl

/-- The resolver of the indirect function is at 4096+16. -/
theorem resolver_there : Gives (ifunc_resolver record.layout object ⟨0#u32,1#u32⟩ function) fun v => v.val = 4112 := by
  refine Gives.imp (IndirectRows.resolver_at record object ⟨0#u32,1#u32⟩ function (n := UScalar.cast .Usize 1#u32) (part := 1#u32) (by simp [bald_input_types.SymbolId.index]) second_section rfl rfl
    (by decide)) fun v ⟨n,out,value,n_,out_,value_,is⟩ => ?_
  obtain rfl := just (kept.symm.trans value_)
  have outs : record.layout.sections.outsecs.val = [{ anySection with addr := 4096#u64, flags := 2#u64 }] := by simp [record]
  rw [outs] at out_
  have : n.val = 0 := by
    have := (List.getElem?_eq_some_iff.mp out_).1
    simpa using this
  rw [this] at out_
  obtain rfl := Option.some.inj out_
  exact is

theorem indirect_offered : Gives (Records.entry record 1#u32 0#u32) fun x => ∀ sym, x = .Ok sym →
    ∃ (t : LoadedTables) (o : Offer), o.kind = 10 ∧ o.value = 4112 ∧ o.size = 4 ∧ t.offers o 1 = true := by
  intro x ran sym eq
  obtain ⟨t,rows,names,text,seat,own,versions⟩ := seated sym
  obtain ⟨resolver,at_,row⟩ := function_row x ran sym eq
  have place := resolver_there _ at_
  let o : Offer := ⟨text,none,1,0,10,4,true,4112,true,false⟩
  refine ⟨t,o,rfl,rfl,rfl,RowConditions.indirect_offers record 1#u32 0#u32 _ (plain _) rfl rfl rfl rfl (by decide) (no_alias _) (by decide) ?_ ?_ x ran sym eq o seat ?_ ?_ rfl ?_ ?_ rfl rfl ?_⟩
  · intro n mem
    have : n ∈ [1#u16] := by simpa [record,Slice.from_val] using mem
    rw [List.mem_singleton.mp this]; decide
  · intro e mem
    have : e ∈ [((4096#u64,8192#u64,1#u16) : Std.U64 × Std.U64 × Std.U16)] := by simpa [record,Slice.from_val] using mem
    rw [List.mem_singleton.mp this]; decide
  · intro n part places p size a b c d e
    obtain rfl : UScalar.cast .Usize 1#u32 = n := by simpa [bald_input_types.SymbolId.index] using a
    obtain rfl : (1#u32 : Std.U32) = part := by simpa [second_section] using b
    obtain rfl := Option.some.inj c
    obtain rfl := Option.some.inj d
    refine ⟨by decide,?_⟩
    have same : (4#u64 : Std.U64) = size := just ((all_of_it _).symm.trans e)
    rw [← same]; rfl
  · show 1 = RowConditions.binding false 0 1
    decide
  · intro resolver' at_'
    exact .inl ⟨(resolver_there _ at_').symm,rfl⟩
  · obtain ⟨_,_,_,_,-,-,-,here | ⟨here,no,-⟩⟩ := row.either
    · rw [here.1]; exact place
    · refine absurd (UScalar.eq_of_val_eq ?_) no
      rw [here,place]; rfl
  · simp [Numbered,o,own,versions]

#print axioms resolver_there
#print axioms indirect_offered
#print axioms common_offered
#print axioms thread_common_offered
#print axioms fixed_offered
#print axioms undefined_asked
#print axioms copy_right
#print axioms alias_right
end RowConditionsExample
