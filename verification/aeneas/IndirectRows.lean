import DynamicRows
import Straight

/-! The row of an indirect function that an object of the link defines, for x86-64. It either says where the resolver is, so that a user calls it, or
it is an ordinary function at the PLT entry that has the function's address. The address of the resolver is its place in the output. -/
open Aeneas Aeneas.Std Result
open PartialLoop (Gives bound)
open bald_output_dyn_entry
open bald_elf_abi (Sym)
open bald_input_types (GlobalId ObjectFile)
open bald_resolve_types (Global)
open bald_layout_types (DynStringOffset)
open DynamicRows (Plain Placed got item number value value_is row placed)
namespace IndirectRows
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {σ : Type} [Foreign σ] [Calls σ]

/-- Whether the program takes the address of the function from its PLT entry. -/
def canonical (r : Records (σ := σ)) (gidx : GlobalId) : Result Bool :=
  std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket bald_got_key.GotTarget) bald_got_key.GotTarget.Insts.CoreCmpEq
    r.layout.synthetic.iplt.canonical (.Global gidx)

/-- Without such a PLT entry the resolver is exported. -/
theorem exports (l : bald_layout_types.Layout (σ := σ)) (x86 : l.target.arch = .X86_64) (lld : Bool) (seen : Std.U8) :
    exports_ifunc_resolver l lld seen false = ok true := by
  unfold exports_ifunc_resolver
  rw [x86]
  have a : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .Ppc64V1 = ok false := by
    simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,bald_elf_types.Arch.read_discriminant,Discriminant.read_discriminant]
  have b : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .X86_64 = ok true := by
    simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,bald_elf_types.Arch.read_discriminant,Discriminant.read_discriminant]
  simp only [a,b,bald_elf_types.Arch.is_aarch64,bald_elf_types.Arch.is_riscv]
  by_cases s : l.dynamic.shared = true <;> simp [s]

theorem address_either (r : Records (σ := σ)) (gidx : GlobalId) (g : Global) (sym : Sym) (code : sym.st_info &&& 15#u8 = 10#u8)
    (resolver : Std.U64) (alias_ : Option Bool) :
    Gives (Records.address r gidx g sym (some resolver) alias_) fun v => (v = resolver ∨ v = value r gidx) ∧
      (r.layout.target.arch = .X86_64 → alias_ = none → canonical r gidx = ok false → v = resolver) := by
  unfold Records.address
  have six : bald_elf_types.STT_TLS = 6#u8 := by simp only [global_simps]
  have not_ : ¬ (10#u8 : Std.U8) = 6#u8 := by decide
  simp only [value_is,bind_ok,bind_tc_ok,core.option.Option.is_some,Option.isSome_some,ite_true,bald_elf_abi.Sym.sym_type,code,six,not_,ite_false,
    bald_input_types.SymbolValue.resolved_value]
  refine Gives.step fun _ _ => Gives.step fun way chosen => Gives.step fun o kept => ?_
  have o_ : o = if way then some resolver else none := by
    simpa [core.option.Option.filter,Records.address.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared7U64Bool,
      Records.address.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared7U64Bool.call_once] using kept.symm
  subst o_
  cases way with
  | true =>
    exact Gives.ret ⟨.inl rfl,fun _ _ _ => rfl⟩
  | false =>
    refine Gives.ret ⟨.inr rfl,fun x86 none_ own => absurd chosen ?_⟩
    subst none_
    intro chosen
    obtain ⟨t,t_,chosen⟩ := bound chosen
    obtain rfl : t = .Global gidx := by simpa [bald_got_key.GotTarget.global] using t_.symm
    obtain ⟨_,_,chosen⟩ := bound chosen
    split at chosen
    · simp at chosen
    · simp only [core.option.Option.unwrap_or_else,Records.address.closure_1.Insts.CoreOpsFunctionFnOnceTupleBool,
        Records.address.closure_1.Insts.CoreOpsFunctionFnOnceTupleBool.call_once,bald_resolve_types.Global.impl.visibility,
        bald_got_key.GotTarget.global,bind_ok,bind_tc_ok,uncurry] at chosen
      unfold canonical at own
      simp [own,exports _ x86] at chosen

/-- What the row says, from the resolver's address and what layout gave the symbol. -/
structure Row (r : Records (σ := σ)) (gidx : GlobalId) (g : Global) (obj : ObjectFile) (s : bald_input_types.InputSymbolId) (source : Sym)
    (resolver : Std.U64) (info : Std.U8) (index : Std.U16) (size at_ : Std.U64) : Prop where
  either : ∃ kind whole i place, bald_elf_types.plain_binding source.st_info r.layout.dynamic.gnu_unique = ok i ∧ Global.defined_info g i = ok kind ∧
    Placed r obj s source place whole ∧
    (at_ = resolver ∧ info = kind ∧ index = place ∧ size = whole ∨
      at_ = value r gidx ∧ at_ ≠ resolver ∧ info = kind &&& 240#u8 ||| 2#u8 ∧ size = 0#u64 ∧
        ∃ found, section_at r.by_addr at_ = ok found ∧ index = found.getD place)

theorem object_is (r : Records (σ := σ)) (gidx : GlobalId) (g : Global) (plain : Plain r gidx) {s : bald_input_types.InputSymbolId} {obj : ObjectFile}
    (file : r.files.val[number s.file]? = some obj) {source : Sym} (symbol : obj.symbols.val[number s.sym]? = some source)
    (code : source.st_info &&& 15#u8 = 10#u8) (own : bald_resolve_types.Resolution.is_defsym_alias r.resolution gidx = ok false) (alias_ : Option Bool) :
    Gives (Records.object r gidx g s alias_) fun x => ∀ info index size at_, x = .Ok (info,index,size,at_) →
      ∃ resolver, ifunc_resolver r.layout obj s source = ok resolver ∧ Row r gidx g obj s source resolver info index size at_ ∧
        (alias_ = none → canonical r gidx = ok false → at_ = resolver) := by
  unfold Records.object
  have ten : bald_elf_types.STT_GNU_IFUNC = 10#u8 := by simp only [global_simps]
  have two : bald_elf_types.STT_FUNC = 2#u8 := by simp only [global_simps]
  simp only [bald_input_types.FileId.index,bald_input_types.SymbolId.index,lift,bind_ok,bind_tc_ok,item,file,symbol,
    core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context,core.result.Result.Insts.CoreOpsTry.branch]
  refine Gives.step fun x spanned => ?_
  cases x with
  | Err e =>
    simp only [bind_ok,bind_tc_ok]
    intro r back
    intros
    rename_i eq
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at back
    rw [← back] at eq
    cases eq
  | Ok both =>
  obtain ⟨place,whole⟩ := both
  simp only [bind_ok,bind_tc_ok,uncurry,bald_elf_abi.Sym.sym_type,ten,code,ite_true]
  refine Gives.step fun o found => ?_
  obtain ⟨resolver,at_,found⟩ := bound found
  obtain rfl : some resolver = o := by simpa using found
  refine Gives.step fun v v_ => Gives.step fun i i_ => Gives.step fun kind kind_ => ?_
  obtain ⟨where_,only_⟩ := address_either r gidx g source code resolver alias_ v v_
  simp only [got,plain.kind,bind_ok,bind_tc_ok]
  rw [show (if r.dynamic.lld = true then ok (whole,kind) else ok (whole,kind) : Result (Std.U64 × Std.U8)) = ok (whole,kind) by split <;> rfl]
  simp only [bind_ok,bind_tc_ok,core.option.Option.is_some_and,Records.object.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool,
    Records.object.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,own,two,Bool.false_eq_true,ite_false,Records.section_of_value]
  have put := placed r obj s source _ spanned _ _ rfl
  by_cases same : v = resolver
  · simp only [same,bne_self_eq_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
    refine Gives.ret fun info index size at' eq => ?_
    cases eq
    exact ⟨resolver,at_,⟨kind,whole,i,place,i_,kind_,put,.inl ⟨rfl,rfl,rfl,rfl⟩⟩,fun _ _ => rfl⟩
  · simp only [bne_iff_ne,ne_eq,same,not_false_eq_true,ite_true]
    refine Gives.step fun all all_ => ?_
    obtain ⟨near,near_,all_⟩ := bound all_
    obtain rfl : (near.getD place,0#u64,kind &&& 240#u8 ||| 2#u8) = all := by
      cases near <;> simpa [core.option.Option.unwrap_or] using all_
    refine Gives.ret fun info index size at' eq => ?_
    cases eq
    exact ⟨resolver,at_,⟨kind,whole,i,place,i_,kind_,put,.inr ⟨where_.resolve_left same,same,rfl,rfl,near,near_,rfl⟩⟩,
      fun none_ own => only_ plain.x86 none_ own⟩

/-- The row of an indirect function that an object of the link defines, and that no script or option makes an alias. -/
theorem indirect (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {s : bald_input_types.InputSymbolId} (def_ : g.def = .Section s) {obj : ObjectFile}
    (file : r.files.val[number s.file]? = some obj) {source : Sym} (symbol : obj.symbols.val[number s.sym]? = some source)
    (code : source.st_info &&& 15#u8 = 10#u8) (own : bald_resolve_types.Resolution.is_defsym_alias r.resolution gidx = ok false) :
    Gives (Records.entry r gidx off) fun x => ∀ sym, x = .Ok sym →
      sym.st_name = off ∧ sym.st_other = g.visibility ∧ ∃ resolver, ifunc_resolver r.layout obj s source = ok resolver ∧
        Row r gidx g obj s source resolver sym.st_info sym.st_shndx sym.st_size sym.st_value ∧
        ((∃ script, Records.resolvers r gidx g = ok (none,script)) → canonical r gidx = ok false → sym.st_value = resolver) := by
  refine Gives.imp (row off plain at_) fun x made sym eq => ?_
  obtain ⟨info,index,size,value',fields_,rfl⟩ := made sym eq
  unfold Records.fields at fields_
  obtain ⟨⟨alias_,script⟩,asked,fields_⟩ := bound fields_
  simp only [def_,uncurry] at fields_
  obtain ⟨x',ran,fields_⟩ := bound fields_
  cases x' with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at fields_
  | Ok all =>
    obtain rfl : all = (info,index,size,value') := by simpa [core.result.Result.Insts.CoreOpsTry.branch] using fields_
    obtain ⟨resolver,a,b,c⟩ := object_is r gidx g plain file symbol code own alias_ _ ran _ _ _ _ rfl
    refine ⟨rfl,rfl,resolver,a,b,fun ⟨script',none_⟩ own => c ?_ own⟩
    rw [asked] at none_
    simp only [ok.injEq,Prod.mk.injEq] at none_
    exact none_.1

/-- The resolver of a function in a section with a place of its own is at that place, after what relaxation deleted. -/
theorem resolver_at (r : Records (σ := σ)) (obj : ObjectFile) (s : bald_input_types.InputSymbolId) (source : Sym) {n part places p}
    (n_ : bald_input_types.SymbolId.index s.sym = ok n) (part_ : ObjectFile.sym_real_section obj n = ok (some part))
    (places_ : r.layout.sections.placements.val[number s.file]? = some places) (p_ : places.val[number part]? = some p) (whole : 2 < number p.out_sec) :
    Gives (ifunc_resolver r.layout obj s source) fun v => ∃ n out value, bald_layout_placement.PlacementTarget.output_index p.out_sec = ok n ∧
      r.layout.sections.outsecs.val[n.val]? = some out ∧
      bald_layout_placement.Deletions.remap r.layout.relocations.deletions ⟨s.file,part⟩ source.st_value = ok value ∧
      v.val = (out.addr.val + p.offset.val + value.val) % 2^64 := by
  unfold ifunc_resolver
  have real : (show Std.U32 from p.out_sec) > bald_layout_placement.PlacementTarget.MERGE := by
    have : bald_layout_placement.PlacementTarget.MERGE.val = 2 := by simp only [global_simps]; rfl
    exact (UScalar.lt_equiv _ _).mpr (by rw [this]; exact whole)
  simp only [n_,part_,bald_input_types.FileId.index,bald_input_types.SectionId.index,lift,bind_ok,bind_tc_ok,item,
    show (alloc.vec.Vec.deref r.layout.sections.placements).val = r.layout.sections.placements.val from Slice.from_val _ _,places_,
    bald_layout_placement.Placements.get,show (UScalar.cast .Usize part : Std.Usize).val = part.val by simp,p_,
    bald_layout_placement.PlacementTarget.output_section]
  rw [ite_eq_left real]
  refine Gives.step fun o3 known => ?_
  obtain ⟨osi,_,known⟩ := bound known
  obtain rfl : some osi = o3 := by simpa using known
  simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,bald_input_types.InputSectionId.new,bind_ok,bind_tc_ok]
  refine Gives.step fun off off_ => Gives.step fun ro moved => Gives.step fun value value_ => Gives.step fun n n_ => Gives.step fun out out_ => ?_
  obtain rfl : source.st_value = off := by
    simpa [core.convert.IntoFrom.into,bald_layout_placement.InputOffset.Insts.CoreConvertFromU64,
      bald_layout_placement.InputOffset.Insts.CoreConvertFromU64.from] using off_
  obtain rfl : ro = value := by simpa [bald_layout_placement.RelaxedOffset.get] using value_
  have out_ := PartialLoop.got out out_
  have sum : ∀ {m : Result Std.U64}, Gives m (fun v => v.val = (out.addr.val + p.offset.val + ro.val) % 2^64) →
      Gives m fun v => ∃ n out value, bald_layout_placement.PlacementTarget.output_index p.out_sec = ok n ∧
      r.layout.sections.outsecs.val[n.val]? = some out ∧
      bald_layout_placement.Deletions.remap r.layout.relocations.deletions ⟨s.file,part⟩ source.st_value = ok value ∧
      v.val = (out.addr.val + p.offset.val + value.val) % 2^64 :=
    fun h => Gives.imp h fun v is => ⟨n,out,ro,n_,out_,moved,is⟩
  apply sum
  first
  | refine Gives.step fun a one => ?_
    intro v two
    have one := UScalar.add_equiv out.addr p.offset
    have two' := UScalar.add_equiv a ro
    simp_all
    scalar_tac
  | try simp only [lift,bind_ok,bind_tc_ok]
    refine Gives.ret ?_
    simp [Std.U64.wrapping_add_val_eq,U64.size,U64.numBits,UScalarTy.numBits]

#print axioms exports
#print axioms indirect
#print axioms resolver_at
end IndirectRows
