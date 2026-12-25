import PlacedSection

/-! Rows of symbols that the linker or a script defines. The value is the one from layout. A thread-local symbol has its offset in the block, and
an indirect function without a PLT entry as its address has the address of its resolver, which `resolvers` returns ([ScriptResolvers](ScriptResolvers.lean)). The symbol
is defined unless a script leaves it undefined. -/
open Aeneas Aeneas.Std Result
open PartialLoop (Gives)
open bald_output_dyn_entry
open bald_input_types (GlobalId)
open bald_resolve_types (Global ScriptSection)
open bald_layout_types (DynStringOffset)
open DynamicRows (Plain find got value number row)
namespace LinkerRows
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The value in the row of a linker's symbol. -/
def shown (r : Records (σ := σ)) (gidx : GlobalId) (kind : Option Std.U8) (resolver : Option Std.U64) : Std.U64 :=
  if kind = some 6#u8 then core.num.U64.wrapping_sub (value r gidx) ((r.layout.synthetic.tls.map (·.vaddr)).getD 0#u64) else resolver.getD (value r gidx)

theorem value_shown (r : Records (σ := σ)) (gidx : GlobalId) (script : Option (Std.U8 × ScriptSection)) (resolver : Option Std.U64) :
    Records.linker_value r script resolver (value r gidx) = ok (shown r gidx (script.map (·.1)) resolver) := by
  have tls : core.option.Option.map_or Records.linker_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleTlsInfoU64 r.layout.synthetic.tls 0#u64 () =
      ok ((r.layout.synthetic.tls.map (·.vaddr)).getD 0#u64) := by
    cases r.layout.synthetic.tls <;> rfl
  have six : bald_elf_types.STT_TLS = 6#u8 := by simp only [global_simps]
  unfold Records.linker_value shown
  cases script with
  | none => cases resolver <;> simp [core.option.Option.is_some_and,core.option.Option.unwrap_or]
  | some s =>
    obtain ⟨kind,place⟩ := s
    by_cases thread : kind = 6#u8 <;> cases resolver <;>
      simp [core.option.Option.is_some_and,core.option.Option.unwrap_or,tls,six,thread,
        Records.linker_value.closure.Insts.CoreOpsFunctionFnOnceTuplePairU8ScriptSectionBool.call_once,uncurry]

/-- The row of a symbol that the linker or a script defines. -/
theorem linked (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) (def_ : g.def = .LinkerDefined) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym →
      ∃ aliases resolver script, Records.resolvers r gidx g = ok (aliases,resolver) ∧ Records.script r gidx = ok script ∧
        sym.st_name = off ∧ sym.st_other = g.visibility ∧ sym.st_value = shown r gidx (script.map (·.1)) resolver ∧
        Records.linker_section r gidx g script (resolver.getD (value r gidx)) (value r gidx) = ok sym.st_shndx := by
  refine Gives.imp (row off plain at_) fun s made sym eq => ?_
  obtain ⟨info,index,size,value',fields_,rfl⟩ := made sym eq
  unfold Records.fields at fields_
  obtain ⟨⟨aliases,resolver⟩,asked,fields_⟩ := PartialLoop.bound fields_
  simp only [def_,uncurry] at fields_
  obtain ⟨val,ran,fields_⟩ := PartialLoop.bound fields_
  obtain rfl : val = (info,index,size,value') := by simpa using fields_
  unfold Records.linker at ran
  obtain ⟨script,script_,ran⟩ := PartialLoop.bound ran
  simp only [DynamicRows.value_is,bald_input_types.SymbolValue.resolved_value,bind_ok,bind_tc_ok] at ran
  obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
  obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
  obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
  have get : core.option.Option.unwrap_or resolver (value r gidx) = resolver.getD (value r gidx) := by cases resolver <;> rfl
  simp only [get,lift,value_shown,bind_ok,bind_tc_ok] at ran
  have placed : ∀ {kind : Result Std.U8} {info' : Std.U8 → Std.U8} {size'},
      (do let i2 ← kind
          let i5 ← Records.linker_section r gidx g script (resolver.getD (value r gidx)) (value r gidx)
          ok (info' i2,i5,size',shown r gidx (script.map (·.1)) resolver)) = ok (info,index,size,value') →
      value' = shown r gidx (script.map (·.1)) resolver ∧
        Records.linker_section r gidx g script (resolver.getD (value r gidx)) (value r gidx) = ok index := by
    intro kind info' size' ran
    obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
    obtain ⟨_,sec,ran⟩ := PartialLoop.bound ran
    simp only [ok.injEq,Prod.mk.injEq] at ran
    obtain ⟨_,rfl,_,rfl⟩ := ran
    exact ⟨rfl,sec⟩
  have both : value' = shown r gidx (script.map (·.1)) resolver ∧
      Records.linker_section r gidx g script (resolver.getD (value r gidx)) (value r gidx) = ok index := by
    first
    | exact placed ran
    | obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
      exact placed ran
  exact ⟨aliases,resolver,script,asked,script_,rfl,rfl,both.1,both.2⟩

/-- The row says that the symbol is defined, unless a script leaves it undefined. `marker` and `pointer` are as in `PlacedSection.numbered`. -/
theorem kept (r : Records (σ := σ)) (rows : ∀ e ∈ r.by_addr.val, e.2.2 ≠ 0#u16) (gidx : GlobalId) (off : DynStringOffset) (g : Global)
    (plain : Plain r gidx) (at_ : r.resolution.globals.val[number gidx]? = some g) (def_ : g.def = .LinkerDefined)
    (marker : ∀ i n, std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket GlobalId) GlobalId.Insts.CoreCmpEq r.marker_sections gidx =
      ok (some (some i)) → Slice.index_usize r.sec_shndx i = ok n → n ≠ 0#u16)
    (pointer : Gives (Records.global_pointer_section r) (· ≠ 0#u16)) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym → sym.st_shndx = 0#u16 →
      ∃ i, core.slice.Slice.binary_search bald_input_types.GlobalId.Insts.CoreCmpOrd (alloc.vec.Vec.deref r.resolution.undefined_assigned) gidx =
        ok (.Ok i) := by
  refine Gives.imp (linked r gidx off g plain at_ def_) fun s made sym eq => ?_
  obtain ⟨_,_,script,_,_,_,_,_,placed⟩ := made sym eq
  exact PlacedSection.numbered r rows gidx g marker pointer script _ _ _ placed

theorem shifted (b : Std.U8) : ∃ y, b <<< 4#i32 = ok y ∧ Std.U8.wrapping_shl b (IScalar.hcast .U32 4#i32) = y ∧ y.val = 16 * b.val % 256 := by
  refine ⟨⟨b.bv <<< 4⟩,by rw [Straight.shl b 4#i32 (by decide)]; rfl,UScalar.eq_of_val_eq rfl,?_⟩
  change (b.bv <<< 4).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mul_comm]; rfl

/-- The type and size that a script's metadata give the symbol. -/
def given (r : Records (σ := σ)) (gidx : GlobalId) : Option (Std.U8 × Std.U64) := r.script_metadata.bind fun m => find m gidx

/-- The type and binding of such a symbol. It has a size only if a script gives it one. `script` and `resolver` are those of `linked`. -/
theorem informed (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) (def_ : g.def = .LinkerDefined) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym →
      ∃ aliases resolver script binding kind, Records.resolvers r gidx g = ok (aliases,resolver) ∧ Records.script r gidx = ok script ∧
        Records.linker_binding r gidx g = ok binding ∧ Records.linker_type r gidx g script resolver = ok kind ∧ sym.st_info.val = 16 * binding.val % 256 ||| kind.val ∧
        sym.st_size = ((given r gidx).map (·.2)).getD 0#u64 := by
  refine Gives.imp (row off plain at_) fun s made sym eq => ?_
  obtain ⟨info,index,size,value',fields_,rfl⟩ := made sym eq
  unfold Records.fields at fields_
  obtain ⟨⟨aliases,resolver⟩,asked,fields_⟩ := PartialLoop.bound fields_
  simp only [def_,uncurry] at fields_
  obtain ⟨val,ran,fields_⟩ := PartialLoop.bound fields_
  obtain rfl : val = (info,index,size,value') := by simpa using fields_
  unfold Records.linker at ran
  obtain ⟨script,script_,ran⟩ := PartialLoop.bound ran
  obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
  obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
  obtain ⟨found,found_,ran⟩ := PartialLoop.bound ran
  obtain ⟨size,size_,ran⟩ := PartialLoop.bound ran
  obtain ⟨binding,binding_,ran⟩ := PartialLoop.bound ran
  obtain ⟨high,checked,wrapped,high_⟩ := shifted binding
  simp only [checked,wrapped,lift,bind_ok,bind_tc_ok] at ran
  obtain ⟨kind,kind_,ran⟩ := PartialLoop.bound ran
  obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
  obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
  simp only [ok.injEq,Prod.mk.injEq] at ran
  obtain ⟨rfl,-,rfl,-⟩ := ran
  refine ⟨aliases,resolver,script,binding,kind,asked,script_,binding_,kind_,?_,?_⟩
  · change (high ||| kind).val = _
    rw [UScalar.val_or,high_]
  · have found_ : given r gidx = found := by
      unfold given
      cases m : r.script_metadata with
      | none => rw [m] at found_; simpa [core.option.Option.and_then] using found_
      | some _ =>
        rw [m] at found_
        simpa [core.option.Option.and_then,Records.linker.closure.Insts.CoreOpsFunctionFnOnceTupleShared5HashMapGlobalIdPairU8U64FxBuildHasherGlobalOptionShared6PairU8U64,
          Records.linker.closure.Insts.CoreOpsFunctionFnOnceTupleShared5HashMapGlobalIdPairU8U64FxBuildHasherGlobalOptionShared6PairU8U64.call_once,got] using found_
    rw [found_]
    cases found with
    | none => simpa [core.option.Option.map_or] using size_.symm
    | some p =>
      obtain ⟨k,n⟩ := p
      simpa [core.option.Option.map_or,Records.linker.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared5PairU8U64U64,
        Records.linker.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared5PairU8U64U64.call_once] using size_.symm

/-- The type for a symbol that is no alias in layout: the one that a script's metadata give, else that of the script's assignment, or none. An indirect function
with a PLT entry of its own and no resolver is an ordinary one. -/
theorem type_is (r : Records (σ := σ)) (gidx : GlobalId) (g : Global) (script : Option (Std.U8 × ScriptSection)) (resolver : Option Std.U64)
    (direct : given r gidx = none → ∀ s, Global.impl.name g = ok s → bald_resolve_types.Resolution.aliased_layout_target r.resolution s = ok none) :
    Gives (Records.linker_type r gidx g script resolver) fun kind => ∃ slot, let written := ((given r gidx).map (·.1)).or (script.map (·.1))
      (written = some 10#u8 → resolver = none → Records.has_slot r gidx = ok slot) ∧
      kind = if written = some 10#u8 ∧ resolver = none ∧ slot = true then 2#u8 else written.getD 0#u8 := by
  have ten : bald_elf_types.STT_GNU_IFUNC = 10#u8 := by simp only [global_simps]
  have two : bald_elf_types.STT_FUNC = 2#u8 := by simp only [global_simps]
  have zero : bald_elf_types.STT_NOTYPE = 0#u8 := by simp only [global_simps]
  -- What follows once the type is known.
  have last : ∀ kind : Std.U8, Gives (if kind = 10#u8 then
        (if core.option.Option.is_none resolver then do
          let b1 ← Records.has_slot r gidx
          if b1 then ok 2#u8 else ok kind
        else ok kind)
      else ok kind) fun k => ∃ slot, (kind = 10#u8 → resolver = none → Records.has_slot r gidx = ok slot) ∧ k = if kind = 10#u8 ∧ resolver = none ∧ slot = true then 2#u8 else kind := by
    intro kind
    by_cases indirect : kind = 10#u8
    · subst indirect
      rw [ite_eq_left rfl]
      cases resolver with
      | some v => exact Gives.ret ⟨false,by simp,by simp⟩
      | none =>
        refine Gives.step fun slot slot_ => ?_
        cases slot with
        | true => exact Gives.ret ⟨true,fun _ _ => slot_,by simp⟩
        | false => exact Gives.ret ⟨false,fun _ _ => slot_,by simp⟩
    · rw [ite_eq_right indirect]
      exact Gives.ret ⟨false,by simp [indirect],by simp [indirect]⟩
  unfold Records.linker_type
  refine Gives.step fun o found_ => ?_
  have found_ : given r gidx = o := by
    unfold given
    cases m : r.script_metadata with
    | none => rw [m] at found_; simpa [core.option.Option.and_then] using found_
    | some _ =>
      rw [m] at found_
      simpa [core.option.Option.and_then,Records.linker_type.closure.Insts.CoreOpsFunctionFnOnceTupleShared5HashMapGlobalIdPairU8U64FxBuildHasherGlobalOptionShared6PairU8U64,
        Records.linker_type.closure.Insts.CoreOpsFunctionFnOnceTupleShared5HashMapGlobalIdPairU8U64FxBuildHasherGlobalOptionShared6PairU8U64.call_once,got] using found_
  subst found_
  cases given_ : given r gidx with
  | some p =>
    obtain ⟨kind,_⟩ := p
    simp only [ten,two]
    refine Gives.imp (last kind) fun k h => ?_
    simpa using h
  | none =>
    refine Gives.step fun s name_ => ?_
    simp only [direct given_ s name_,bind_ok,bind_tc_ok,zero,ten,two]
    refine Gives.step fun kind kind_ => ?_
    have kind_ : kind = (script.map (·.1)).getD 0#u8 := by
      cases script <;> simpa [core.option.Option.map_or,Records.linker_type.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairU8ScriptSectionU8,
        Records.linker_type.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairU8ScriptSectionU8.call_once,uncurry] using kind_.symm
    refine Gives.imp (last kind) fun k ⟨slot,one,two⟩ => ⟨slot,?_⟩
    cases script with
    | none =>
      obtain rfl := kind_
      simpa using two
    | some p =>
      obtain rfl : kind = p.1 := kind_
      exact ⟨fun h => one (Option.some.inj h),by simpa using two⟩

/-- A symbol whose definition no script has rejected is global. -/
theorem binding_is (r : Records (σ := σ)) (gidx : GlobalId) (g : Global)
    (kept : bald_resolve_types.RejectedSymbols.get r.resolution.rejected_symbols gidx = ok none) : Records.linker_binding r gidx g = ok 1#u8 := by
  have one : bald_elf_types.STB_GLOBAL = 1#u8 := by simp only [global_simps]
  unfold Records.linker_binding
  simp only [kept,bind_ok,bind_tc_ok,one]

#print axioms linked
#print axioms binding_is
#print axioms informed
#print axioms type_is
#print axioms kept
end LinkerRows
