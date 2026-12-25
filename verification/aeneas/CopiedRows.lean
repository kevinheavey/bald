import DynamicRows

/-! Rows of the dynamic symbol table that do not depend on where layout put an object's section: the copy of a library's variable and the
other names of it, a symbol that nothing defines, and one with a fixed value. -/
open Aeneas Aeneas.Std Result
open PartialLoop (Gives)
open bald_output_dyn_entry
open bald_input_types (GlobalId)
open bald_resolve_types (Global)
open bald_layout_types (DynStringOffset CopyAlias DynamicMetadata)
open DynamicRows (Plain find got value number row)
namespace CopiedRows
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {σ : Type} [Foreign σ] [Calls σ]

/-- An error is no row. -/
local macro "fails" : tactic => `(tactic| (
  intro r back
  intros
  rename_i eq
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at back
  rw [← back] at eq
  cases eq))

/-- The binding, as the upper half of `st_info`. -/
def bound (weak : Bool) : Std.U8 := if weak then 32#u8 else 16#u8

theorem low (i : Std.U16) : bald_elf_types.SHN_UNDEF = 0#u16 ∧ (i = bald_elf_types.SHN_UNDEF ↔ i = 0#u16) := by
  have : bald_elf_types.SHN_UNDEF = 0#u16 := by simp only [global_simps]
  exact ⟨this,by rw [this]⟩

/-- Everything that turns the shifts of a binding into numbers. -/
local macro "bindings" "at" h:ident : tactic => `(tactic|
  simp [lift,bald_elf_types.STB_GLOBAL,bald_elf_types.STB_WEAK,DynamicRows.high1,DynamicRows.high2,DynamicRows.high1',DynamicRows.high2'] at $h:ident)

/-- Another name for a copied variable has the place of the copy. -/
theorem aliased (a : CopyAlias) (dynamic : DynamicMetadata) (copies : std.collections.hash.map.HashMap GlobalId (Std.U64 × Std.U16 × Bool)) :
    Gives (alias_symbol a dynamic copies) fun s => ∀ sym, s = .Ok sym →
      ∃ copy at_ index weak, dynamic.copies.val[(show Std.U32 from a.copy).val]? = some copy ∧ find copies copy.global = some (at_,index,weak) ∧
        sym = ⟨a.name,bound a.weak ||| a.sym_type,0#u8,index,at_,a.size⟩ := by
  unfold alias_symbol
  refine Gives.step fun v _ => ?_
  refine Gives.step fun valid _ => ?_
  cases valid with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    fails
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,bald_layout_types.CopyRelocationId.index,lift]
  rw [DynamicRows.item,show dynamic.copies.deref.val = dynamic.copies.val from Slice.from_val _ _]
  cases copy_ : dynamic.copies.val[(show Std.U32 from a.copy).val]? with
  | none =>
    simp only [copy_,core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context,bind_ok,bind_tc_ok]
    fails
  | some copy =>
  simp only [copy_,core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context,bind_ok,bind_tc_ok,got]
  cases at_ : find copies copy.global with
  | none =>
    simp only [bind_ok,bind_tc_ok]
    fails
  | some place =>
  obtain ⟨place,index,weak⟩ := place
  simp only [bind_ok,bind_tc_ok,uncurry,DynStringOffset.get]
  intro s made sym eq
  subst eq
  refine ⟨copy,place,index,weak,rfl,at_,?_⟩
  cases w : a.weak <;> rw [w] at made <;> bindings at made <;> exact made.symm

/-- The row of a variable of a library that the loader copies into the file: it has the place of the copy, and the kind and size of the library's
variable. The binding comes from the copy, or from the reference if Bald acts as ld.lld. -/
theorem copied (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {library kind size weak} (def_ : g.def = .Dynamic library kind size weak)
    {place index own} (copy : find r.copy_addresses gidx = some (place,index,own)) (real : index ≠ 0#u16) (common : g.lost_copy ≠ .Unique) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym →
      sym = ⟨off,bound (if r.dynamic.lld then weak else own) ||| kind,g.visibility,index,place,size⟩ := by
  refine Gives.imp (row off plain at_) fun s made sym eq => ?_
  obtain ⟨info,index',size',value',fields_,rfl⟩ := made sym eq
  unfold Records.fields at fields_
  obtain ⟨⟨_,_⟩,_,fields_⟩ := PartialLoop.bound fields_
  simp only [def_,uncurry] at fields_
  obtain ⟨val,ran,fields_⟩ := PartialLoop.bound fields_
  obtain rfl : val = (info,index',size',value') := by simpa using fields_
  unfold Records.import at ran
  have other : bald_resolve_types.LostCopy.Insts.CoreCmpPartialEqLostCopy.eq g.lost_copy .Unique = ok false := by
    cases h : g.lost_copy <;> first | exact absurd h common | simp [bald_resolve_types.LostCopy.Insts.CoreCmpPartialEqLostCopy.eq,Discriminant.read_discriminant,
    bald_resolve_types.LostCopy.read_discriminant]
  have same : undefined_type kind index = ok kind := by
    unfold undefined_type
    simp only [(low index).2,real,ite_false,ite_self]
  simp only [DynamicRows.value_is,got,copy,plain.kind,other,lift,core.option.Option.copied,core.option.Option.unwrap_or,uncurry,DynamicRows.same_kind,same,
    bind_ok,bind_tc_ok] at ran
  cases l : r.dynamic.lld <;> cases weak <;> cases own <;> simp only [l,Bool.false_eq_true,ite_true,ite_false,bind_ok,bind_tc_ok] at ran ⊢ <;>
    bindings at ran <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := ran <;> rfl

/-- The row of a symbol that nothing defines. It is weak if no reference needs it, and it has the kind that the references give it. -/
theorem undefined (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) (def_ : g.def = .WeakUndef ∨ g.def = .DeferredUndef) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym →
      ∃ strong, Global.strong_reference g = ok strong ∧
        sym = ⟨off,bound strong.isNone ||| (if g.undef_type &&& 15#u8 = 10#u8 then 2#u8 else g.undef_type &&& 15#u8),g.visibility,0#u16,0#u64,0#u64⟩ := by
  refine Gives.imp (row off plain at_) fun s made sym eq => ?_
  obtain ⟨info,index,size,value',fields_,rfl⟩ := made sym eq
  unfold Records.fields at fields_
  obtain ⟨⟨_,_⟩,_,fields_⟩ := PartialLoop.bound fields_
  have ran : Records.undefined r gidx g = ok (info,index,size,value') := by
    rcases def_ with d | d <;> simp only [d,uncurry] at fields_ <;>
    · obtain ⟨val,ran,fields_⟩ := PartialLoop.bound fields_
      obtain rfl : val = (info,index,size,value') := by simpa using fields_
      exact ran
  unfold Records.undefined at ran
  obtain ⟨strong,strong_,ran⟩ := PartialLoop.bound ran
  refine ⟨strong,strong_,?_⟩
  simp only [got,plain.kind,core.option.Option.map,core.option.Option.unwrap_or_else,Records.undefined.closure_1.Insts.CoreOpsFunctionFnOnceTupleU8.call_once,
    Global.unresolved_type,(low 0#u16).1,(low 0#u16).1 ▸ DynamicRows.undefined_kind (g.undef_type &&& 15#u8),bind_ok,bind_tc_ok] at ran
  cases strong <;> simp only [core.option.Option.is_some,Option.isSome,Bool.false_eq_true,ite_true,ite_false,bind_ok,bind_tc_ok] at ran <;>
    bindings at ran <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := ran <;> rfl

/-- The row of a symbol with a fixed value, which does not move with the file. -/
theorem fixed (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {v size kind b} (def_ : g.def = .Absolute v size kind b) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym → sym = ⟨off,bound false ||| kind,g.visibility,0xfff1#u16,v,size⟩ := by
  refine Gives.imp (row off plain at_) fun s made sym eq => ?_
  obtain ⟨info,index,size,value',fields_,rfl⟩ := made sym eq
  unfold Records.fields at fields_
  obtain ⟨⟨_,_⟩,_,fields_⟩ := PartialLoop.bound fields_
  simp only [def_,uncurry] at fields_
  have abs_ : bald_elf_types.SHN_ABS = 0xfff1#u16 := by simp only [global_simps]
  bindings at fields_
  rw [abs_] at fields_
  obtain ⟨rfl,rfl,rfl,rfl⟩ := fields_
  rfl

/-- The row of a common symbol. An ordinary one is in the section for them and has its address. A thread-local one has its offset in the block; nothing is said
about its section. -/
theorem common (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {size align} (def_ : g.def = .Common size align) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym →
      ∃ kind index, Global.common_type g r.dynamic.lld = ok kind ∧
        (g.tls &&& bald_resolve_types.TLS_COMMON = 0#u8 → sym = ⟨off,bound false ||| kind,g.visibility,r.common_shndx,value r gidx,size⟩) ∧
        (g.tls &&& bald_resolve_types.TLS_COMMON ≠ 0#u8 →
          sym = ⟨off,bound false ||| kind,g.visibility,index,core.num.U64.wrapping_sub (value r gidx) ((r.layout.synthetic.tls.map (·.vaddr)).getD 0#u64),size⟩) := by
  refine Gives.imp (row off plain at_) fun s made sym eq => ?_
  obtain ⟨info,index,size',value',fields_,rfl⟩ := made sym eq
  unfold Records.fields at fields_
  obtain ⟨⟨_,_⟩,_,fields_⟩ := PartialLoop.bound fields_
  simp only [def_,uncurry] at fields_
  obtain ⟨val,ran,fields_⟩ := PartialLoop.bound fields_
  obtain rfl : val = (info,index,size',value') := by simpa using fields_
  unfold Records.common at ran
  have tls : core.option.Option.map_or Records.common.closure.Insts.CoreOpsFunctionFnOnceTupleTlsInfoU64 r.layout.synthetic.tls 0#u64 () =
      ok ((r.layout.synthetic.tls.map (·.vaddr)).getD 0#u64) := by
    cases r.layout.synthetic.tls <;> rfl
  simp only [tls,DynamicRows.value_is,lift,bind_ok,bind_tc_ok] at ran
  obtain ⟨place,found,ran⟩ := PartialLoop.bound ran
  simp only [bald_elf_types.STB_GLOBAL,DynamicRows.high1,DynamicRows.high1',bind_ok,bind_tc_ok] at ran
  obtain ⟨kind,kind_,ran⟩ := PartialLoop.bound ran
  refine ⟨kind,index,kind_,fun no => ?_,fun yes => ?_⟩
  · simp only [no,bne_self_eq_false,Bool.false_eq_true,ite_false,bald_input_types.SymbolValue.resolved_value,bind_ok,bind_tc_ok] at found ran
    obtain rfl : r.common_shndx = place := by simpa using found
    have zero : core.num.U64.wrapping_sub (value r gidx) 0#u64 = value r gidx := by
      apply UScalar.eq_of_val_eq; simp [core.num.U64.wrapping_sub]
    simp only [zero,Result.ok.injEq,Prod.mk.injEq] at ran
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ran
    rfl
  · have yes' : (g.tls &&& bald_resolve_types.TLS_COMMON != 0#u8) = true := by simpa using yes
    simp only [yes',ite_true,bald_input_types.SymbolValue.resolved_value,bind_ok,bind_tc_ok,Result.ok.injEq,Prod.mk.injEq] at ran
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ran
    rfl

#print axioms common
#print axioms aliased
#print axioms copied
#print axioms undefined
#print axioms fixed
end CopiedRows
