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

/-- The section is thread-local and holds the address. -/
def Holds (s : bald_layout_merge_types.OutputSection (σ := σ)) (v : Std.U64) : Prop := s.flags &&& 1024#u64 ≠ 0#u64 ∧ s.addr.val ≤ v.val ∧ v.val < s.addr.val + s.size.val ∧ s.addr.val + s.size.val < 2^64

theorem read_at {α : Type} {v : Slice α} {i : Std.Usize} : Gives (Slice.index_usize v i) fun x => v.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y at_
    obtain rfl : y = x := by simpa using ran
    simpa using at_

/-- A search from the front that finds nothing has seen no item that the test takes. -/
theorem unseen {T P : Type} (pred : core.ops.function.FnMut P T Bool) (s : Slice T) (p : P) (good : T → Prop) (same : ∀ x, Gives (pred.call_mut p x) fun b => b.2 = p)
    (hit : ∀ x, good x → Gives (pred.call_mut p x) fun b => b.1 = true) :
    Gives (core.slice.iter.IteratorSliceIter.position pred ⟨s,0⟩ p) fun r => r.1 = none → ∀ x ∈ s.val, ¬good x := by
  unfold core.slice.iter.IteratorSliceIter.position core.iter.traits.iterator.Iterator.position.default
  refine Gives.loops (fun x => x.1.slice = s ∧ x.2.1 = p ∧ ∀ (k : Nat) y, k < x.1.i → s.val[k]? = some y → ¬good y) ?_ ⟨rfl,rfl,fun k y lt => absurd lt (by simp)⟩
  rintro ⟨it,q,n⟩ ⟨rfl,rfl,seen⟩
  dsimp only at seen ⊢
  unfold core.iter.traits.iterator.Iterator.positionStep
  refine Gives.step fun ⟨o,it'⟩ got => ?_
  obtain ⟨keeps,ends,more⟩ := PartialLoop.next_element _ got
  dsimp only at keeps ends more
  cases o with
  | none =>
    refine Gives.ret fun _ x mem => ?_
    obtain ⟨k,at_⟩ := List.getElem?_of_mem mem
    exact seen k x (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 at_).1 (ends rfl).1) at_
  | some a =>
    obtain ⟨at_,next⟩ := more a rfl
    refine Gives.step fun ⟨yes,q'⟩ ran => ?_
    have q_ : q' = q := same a _ ran
    cases yes with
    | true => exact Gives.ret fun h => by cases h
    | false =>
      refine Gives.step fun _ _ => Gives.ret ⟨keeps,q_,fun k y lt at_k => ?_⟩
      dsimp only at lt
      by_cases old : k < it.i
      · exact seen k y old at_k
      · obtain rfl : k = it.i := by omega
        obtain rfl := Option.some.inj (at_.symm.trans at_k)
        intro g
        have := hit a g _ ran
        cases this

/-- If a thread-local section holds the address, then the symbol gets the number of a section. -/
theorem thread_section (r : Records (σ := σ)) (v : Std.U64) (some_ : ∃ s ∈ r.layout.sections.outsecs.val, Holds s v) :
    Gives (do
      let i1 ← core.slice.Slice.iter (alloc.vec.Vec.deref r.layout.sections.outsecs)
      let (o,_) ← core.slice.iter.IteratorSliceIter.position Records.common.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5OutputSectionBool i1 v
      let o1 ← core.option.Option.map Records.common.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU16 o r.sec_shndx
      ok (core.option.Option.unwrap_or o1 0#u16)) fun n => n ∈ r.sec_shndx.val := by
  refine Gives.step fun i1 iter => Gives.step fun ⟨o,rest⟩ ran => Gives.step fun o1 mapped => Gives.ret ?_
  obtain rfl : (⟨alloc.vec.Vec.deref r.layout.sections.outsecs,0⟩ : core.slice.iter.Iter _) = i1 := by simpa [core.slice.Slice.iter] using iter
  cases o with
  | some m =>
    obtain ⟨n,read,mapped⟩ := PartialLoop.bound mapped
    obtain rfl : some n = o1 := by simpa using mapped
    exact List.mem_of_getElem? (read_at _ read)
  | none =>
    obtain ⟨s,mem,holds⟩ := some_
    refine absurd holds (unseen _ _ v (Holds · v) (fun x => ?_) (fun x good => ?_) _ ran rfl s (by unfold alloc.vec.Vec.deref; rw [Slice.from_val]; exact mem))
    · change Gives (Records.common.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5OutputSectionBool.call_mut v x) _
      unfold Records.common.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5OutputSectionBool.call_mut
      refine Gives.step fun _ _ => Gives.step fun _ _ => ?_
      split
      · refine Gives.step fun _ _ => ?_
        split
        · exact Gives.step fun _ _ => Gives.ret rfl
        · exact Gives.ret rfl
      · exact Gives.ret rfl
    · obtain ⟨test,low,high,fits⟩ := good
      change Gives (Records.common.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5OutputSectionBool.call_mut v x) _
      unfold Records.common.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5OutputSectionBool.call_mut
      refine Gives.step fun flag flag_ => Gives.step fun masked mask => ?_
      have flag_ : flag = 1024#u64 := by
        unfold bald_elf_types.SHF_TLS at flag_
        have one : (1#u64 : Std.U64) <<< 10#i32 = ok 1024#u64 := (Straight.shl _ _ (by decide)).trans (congrArg ok (UScalar.eq_of_val_eq rfl))
        have := one.symm.trans flag_
        simp only [ok.injEq] at this
        exact this.symm
      subst flag_
      obtain rfl : x.flags &&& 1024#u64 = masked := by simpa [lift] using mask
      rw [ite_eq_left (by simpa using test)]
      refine Gives.step fun a value_ => ?_
      obtain rfl : v = a := by simpa [bald_input_types.SymbolValue.resolved_value] using value_
      rw [ite_eq_left (by exact low)]
      refine Gives.step fun z sum_ => Gives.ret ?_
      obtain ⟨z',checked,wrapped,z_⟩ := Straight.plus64 x.addr x.size (by scalar_tac)
      obtain rfl : z' = z := by simpa [checked,wrapped,lift] using sum_
      exact decide_eq_true (by change v.val < z'.val; omega)

/-- The row of a common symbol. An ordinary one is in the section for them and has its address. A thread-local one has its offset in the block, and the number
of the thread-local section with its address. -/
theorem common (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {size align} (def_ : g.def = .Common size align) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym →
      ∃ kind index, Global.common_type g r.dynamic.lld = ok kind ∧
        (g.tls &&& bald_resolve_types.TLS_COMMON = 0#u8 → sym = ⟨off,bound false ||| kind,g.visibility,r.common_shndx,value r gidx,size⟩) ∧
        (g.tls &&& bald_resolve_types.TLS_COMMON ≠ 0#u8 →
          sym = ⟨off,bound false ||| kind,g.visibility,index,core.num.U64.wrapping_sub (value r gidx) ((r.layout.synthetic.tls.map (·.vaddr)).getD 0#u64),size⟩ ∧
            ((∃ s ∈ r.layout.sections.outsecs.val, Holds s (value r gidx)) → index ∈ r.sec_shndx.val)) := by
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
    refine ⟨rfl,fun some_ => thread_section r _ some_ _ ?_⟩
    simpa only [yes',ite_true] using found

#print axioms common
#print axioms aliased
#print axioms copied
#print axioms undefined
#print axioms fixed
end CopiedRows
