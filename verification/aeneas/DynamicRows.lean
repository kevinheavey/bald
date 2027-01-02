import OutputDynEntry
import PartialLoop

/-! What a row of the dynamic symbol table says about its symbol: one that a shared library defines, and one that an object defines in
a section that has a place of its own in the output. This is for x86-64. [CopiedRows](CopiedRows.lean)
has copies, their other names, and symbols without a definition or with a fixed value. It also has common
symbols. [LinkerRows](LinkerRows.lean) has symbols of the linker and of scripts,
and [IndirectRows](IndirectRows.lean) has indirect functions. -/
open Aeneas Aeneas.Std Result
open PartialLoop (Gives)
open bald_output_dyn_entry
open bald_input_types (GlobalId ObjectFile)
open bald_resolve_types (Global)
open bald_layout_types (DynStringOffset)
open bald_elf_abi (Sym)
namespace DynamicRows
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {σ : Type} [Foreign σ] [Calls σ]

abbrev number (x : Std.U32) : Nat := x.val

/-- What a map has for this global. -/
def find {V : Type} (m : std.collections.hash.map.HashMap GlobalId V) (g : GlobalId) : Option V :=
  (m.entries.find? (fun e => decide (g = e.1))).map Prod.snd

theorem got {V : Type} (m : std.collections.hash.map.HashMap GlobalId V) (g : GlobalId) :
    std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket GlobalId) bald_input_types.GlobalId.Insts.CoreCmpEq m g = ok (find m g) :=
  std.collections.hash.map.HashMap.get.spec _ _ m g id (fun _ _ => rfl) (fun _ => rfl)

theorem item {T : Type} (s : Slice T) (x : Std.U32) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s (UScalar.cast .Usize x) = ok s.val[x.val]? := by
  have : (UScalar.cast .Usize x : Std.Usize).val = x.val := by simp
  rw [← this]; rfl

/-- The value that resolution and layout gave a global. -/
def value (r : Records (σ := σ)) (gidx : GlobalId) : Std.U64 := (r.resolution.values.val[number gidx]?).getD 0#u64

theorem value_is (r : Records (σ := σ)) (gidx : GlobalId) :
    bald_resolve_types.GlobalValues.get r.resolution.values gidx = ok (value r gidx) := by
  unfold bald_resolve_types.GlobalValues.get GlobalId.index
  simp only [lift,bind_ok,bind_tc_ok]
  rw [item]
  have deref_ : (alloc.vec.Vec.deref r.resolution.values).val = r.resolution.values.val := Slice.from_val _ _
  rw [deref_]
  unfold value
  cases h : r.resolution.values.val[number gidx]? with
  | none => simp [core.option.Option.copied,h,bald_input_types.SymbolValue.ZERO]
  | some x => simp [core.option.Option.copied,h]

/-- What this theorem file covers. -/
structure Plain (r : Records (σ := σ)) (gidx : GlobalId) : Prop where
  x86 : r.layout.target.arch = .X86_64
  /-- No script defines the symbol. -/
  own : find r.resolution.original_script_defs gidx = none
  kind : find r.dynamic.dynsym_undef_overrides gidx = none

theorem other_is {r : Records (σ := σ)} {gidx : GlobalId} (plain : Plain r gidx) (g : Global) : Records.other r gidx g = ok g.visibility := by
  unfold Records.other
  rw [plain.x86]
  simp [bald_resolve_types.Global.impl.visibility,bald_elf_types.Arch.variant_cc,bald_elf_types.Arch.is_aarch64,bald_elf_types.Arch.is_riscv]

theorem kept_is {r : Records (σ := σ)} {gidx : GlobalId} (plain : Plain r gidx) (info : Std.U8) (size : Std.U64) :
    Records.kept r gidx info size = ok (info,size) := by
  unfold Records.kept
  rw [got,plain.own]
  split <;> simp

/-- An error is no row. -/
local macro "fails" : tactic => `(tactic| (
  intro r back
  intros
  rename_i eq
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at back
  rw [← back] at eq
  cases eq))

/-- A row has the name that layout gave it, and the visibility of the symbol. -/
theorem row {r : Records (σ := σ)} {gidx : GlobalId} (off : DynStringOffset) {g : Global} (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym →
      ∃ info index size value, Records.fields r gidx g = ok (.Ok (info,index,size,value)) ∧ sym = ⟨off,info,g.visibility,index,value,size⟩ := by
  unfold Records.entry
  refine Gives.step fun v _ => ?_
  refine Gives.step fun valid _ => ?_
  cases valid with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    fails
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,GlobalId.index,lift]
    rw [item,show r.resolution.globals.deref.val = r.resolution.globals.val from Slice.from_val _ _]
    simp only [at_,bind_ok,bind_tc_ok,core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context]
    refine Gives.step fun fields made => ?_
    cases fields with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
      fails
    | Ok all =>
      obtain ⟨info,index,size,value⟩ := all
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,uncurry,kept_is plain,other_is plain,DynStringOffset.get]
      refine Gives.ret fun sym eq => ?_
      cases eq
      exact ⟨info,index,size,value,made,rfl⟩

theorem same_kind (kind : Std.U8) : (UScalar.cast .U8 (core.convert.num.FromU16U8.from kind) : Std.U8) = kind := by
  apply UScalar.eq_of_val_eq
  have small : kind.val < 2^8 := by simpa using kind.hBounds
  have wide : (core.convert.num.FromU16U8.from kind).val = kind.val := by
    change (BitVec.setWidth 16 kind.bv).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide)]; rfl
  rw [UScalar.cast_val_eq,wide]; exact Nat.mod_eq_of_lt small

/-- An undefined symbol is no IFUNC. -/
theorem undefined_kind (kind : Std.U8) : undefined_type kind bald_elf_types.SHN_UNDEF = ok (if kind = 10#u8 then 2#u8 else kind) := by
  unfold undefined_type
  simp only [global_simps]
  split <;> rfl

theorem four : 0 ≤ (4#i32 : Std.I32).val ∧ (4#i32 : Std.I32).toNat < UScalarTy.U8.numBits := by decide
theorem high1 : 1#u8 <<< 4#i32 = ok 16#u8 := by rw [Straight.shl _ _ four]; rfl
theorem high2 : 2#u8 <<< 4#i32 = ok 32#u8 := by rw [Straight.shl _ _ four]; rfl
theorem high1' : Std.U8.wrapping_shl 1#u8 (IScalar.hcast .U32 4#i32) = 16#u8 := by decide
theorem high2' : Std.U8.wrapping_shl 2#u8 (IScalar.hcast .U32 4#i32) = 32#u8 := by decide

theorem or_val (a b : Std.U8) : (a ||| b).val = a.val ||| b.val := by
  show (a.bv ||| b.bv).toNat = _
  rw [BitVec.toNat_or]; rfl

theorem with_kind : ∀ (binding : Nat) (kind : Std.U8), kind.val < 16 → (binding = 1 ∨ binding = 2) → ((binding * 16) ||| kind.val) = binding * 16 + kind.val := by
  have : ∀ b ∈ [1,2], ∀ k : Fin 16, ((b * 16) ||| k.val) = b * 16 + k.val := by decide
  intro b kind small is
  exact this b (by simpa using is) ⟨kind.val,small⟩

/-- The row of a symbol that a shared library defines and that has no copy: it is undefined, with the binding of the reference. Its value
is zero, or in a program the PLT entry that stands for the function's address. -/
theorem imported (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {library kind size weak} (def_ : g.def = .Dynamic library kind size weak)
    (copy : find r.copy_addresses gidx = none) (common : g.lost_copy ≠ .Unique) (type_ : kind.val < 16) :
    Gives (Records.entry r gidx off) fun s => ∀ sym, s = .Ok sym →
      sym.st_name = off ∧ sym.st_shndx = 0#u16 ∧ sym.st_size = 0#u64 ∧ sym.st_other = g.visibility ∧
      (sym.st_value = 0#u64 ∨ r.layout.dynamic.shared = false ∧ (find r.dynamic.plt_map gidx).isSome ∧ sym.st_value = value r gidx) ∧
      sym.st_info.val = (if weak then 2 else 1) * 16 + (if kind = 10#u8 then 2 else kind.val) := by
  refine Gives.imp (row off plain at_) fun s made sym eq => ?_
  obtain ⟨info,index,size',value',fields_,rfl⟩ := made sym eq
  unfold Records.fields at fields_
  obtain ⟨⟨_,_⟩,_,fields_⟩ := PartialLoop.bound fields_
  simp only [def_,uncurry] at fields_
  obtain ⟨val,ran,fields_⟩ := PartialLoop.bound fields_
  obtain rfl : val = (info,index,size',value') := by simpa using fields_
  unfold Records.import at ran
  simp only [value_is,got,copy,plain.kind,bind_ok,bind_tc_ok] at ran
  have other : bald_resolve_types.LostCopy.Insts.CoreCmpPartialEqLostCopy.eq g.lost_copy .Unique = ok false := by
    cases h : g.lost_copy <;> first | exact absurd h common | simp [bald_resolve_types.LostCopy.Insts.CoreCmpPartialEqLostCopy.eq,Discriminant.read_discriminant,
    bald_resolve_types.LostCopy.read_discriminant]
  simp only [other,lift,bind_ok,bind_tc_ok,core.option.Option.copied,core.option.Option.unwrap_or,uncurry,same_kind] at ran
  obtain ⟨⟨_,shndx,value1,size1⟩,first,ran⟩ := PartialLoop.bound ran
  obtain ⟨⟨i1,i2⟩,inner,made'⟩ := PartialLoop.bound first
  obtain ⟨rfl,rfl,rfl,rfl⟩ : none = _ ∧ i1 = shndx ∧ i2 = value1 ∧ 0#u64 = size1 := by simpa using made'
  have undef : i1 = bald_elf_types.SHN_UNDEF ∧ (i2 = 0#u64 ∨ r.layout.dynamic.shared = false ∧ (find r.dynamic.plt_map gidx).isSome ∧ i2 = value r gidx) := by
    split at inner
    · rename_i some_
      split at inner
      · obtain ⟨rfl,rfl⟩ : bald_elf_types.SHN_UNDEF = i1 ∧ 0#u64 = i2 := by simpa using inner
        exact ⟨rfl,.inl rfl⟩
      · rename_i own
        obtain ⟨b,_,then_⟩ := PartialLoop.bound inner
        obtain ⟨v,v_,last⟩ := PartialLoop.bound then_
        obtain ⟨rfl,rfl⟩ : bald_elf_types.SHN_UNDEF = i1 ∧ v = i2 := by simpa using last
        refine ⟨rfl,?_⟩
        split at v_
        · refine .inr ⟨by simpa using own,some_,?_⟩
          simpa [bald_input_types.SymbolValue.resolved_value] using v_.symm
        · exact .inl (by simpa using v_.symm)
    · obtain ⟨rfl,rfl⟩ : bald_elf_types.SHN_UNDEF = i1 ∧ 0#u64 = i2 := by simpa using inner
      exact ⟨rfl,.inl rfl⟩
  obtain ⟨rfl,where_⟩ := undef
  simp only [uncurry,undefined_kind,bind_ok,bind_tc_ok] at ran
  have one : ∃ b : Std.U8, b.val = (if weak then 2 else 1) ∧ ∃ i : Std.U8, i.val = b.val * 16 ∧
      ok (i ||| (if kind = 10#u8 then 2#u8 else kind),bald_elf_types.SHN_UNDEF,0#u64,i2) = ok (info,index,size',value') := by
    rw [show (if r.dynamic.lld = true then ok weak else ok weak : Result Bool) = ok weak by split <;> rfl] at ran
    simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false] at ran
    cases weak
    · exact ⟨1#u8,rfl,16#u8,rfl,by simpa [lift,bald_elf_types.STB_GLOBAL,high1,high1'] using ran⟩
    · exact ⟨2#u8,rfl,32#u8,rfl,by simpa [lift,bald_elf_types.STB_WEAK,high2,high2'] using ran⟩
  obtain ⟨b,b_,i,i_,row_⟩ := one
  obtain ⟨rfl,rfl,rfl,rfl⟩ : (i ||| (if kind = 10#u8 then 2#u8 else kind)) = info ∧ bald_elf_types.SHN_UNDEF = index ∧ 0#u64 = size' ∧ i2 = value' := by
    simpa using row_
  refine ⟨rfl,by simp only [global_simps],rfl,rfl,where_,?_⟩
  have low : (if kind = 10#u8 then 2#u8 else kind).val = if kind = 10#u8 then 2 else kind.val := by split <;> rfl
  show (i ||| (if kind = 10#u8 then 2#u8 else kind)).val = _
  rw [or_val]
  rw [i_,with_kind _ _ (by rw [low]; split <;> omega) (by rw [b_]; cases weak <;> simp),b_,low]

/-! ## Symbols of objects -/

/-- The header index of the output section that this place is in. The numbers 0 to 2 mean no section, unwind data and merged data. -/
theorem header (r : Records (σ := σ)) (p : bald_layout_placement.Placement) (whole : 2 < number p.out_sec) :
    Gives (Records.header_index r p) fun x => ∀ i, x = .Ok i → r.sec_shndx.val[2^32 - 1 - number p.out_sec]? = some i := by
  unfold Records.header_index
  have no (n : Std.U32) (le : n.val ≤ 2) : bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq p.out_sec n = ok false := by
    have : p.out_sec ≠ n := by rintro same; rw [same] at whole; exact absurd whole (Nat.not_lt.mpr le)
    simp [bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,this]
  have a : bald_layout_placement.DROPPED.val ≤ 2 := by simp only [global_simps]; decide
  have b : bald_layout_placement.EH_FRAME_SEC.val ≤ 2 := by simp only [global_simps]; decide
  have c : bald_layout_placement.MERGE_SEC.val ≤ 2 := by simp only [global_simps]; decide
  simp only [no _ a,no _ b,no _ c,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  refine Gives.step fun i index_ => ?_
  have index_ : i.val = 2^32 - 1 - number p.out_sec := by
    unfold bald_layout_placement.PlacementTarget.output_index at index_
    have this : UScalar.cast .Usize (~~~ (show Std.U32 from p.out_sec)) = i := by
      first
      | obtain ⟨_,_,then_⟩ := PartialLoop.bound index_
        obtain ⟨_,_,last⟩ := PartialLoop.bound then_
        simpa [lift] using last
      | simpa [lift] using index_
    rw [← this,UScalar.cast_val_eq]
    have not_ : (~~~ (show Std.U32 from p.out_sec)).val = 2^32 - 1 - number p.out_sec := by
      show (~~~ (show Std.U32 from p.out_sec).bv).toNat = _
      rw [BitVec.toNat_not]; rfl
    refine (congrArg (· % 2 ^ UScalarTy.Usize.numBits) not_).trans (Nat.mod_eq_of_lt ?_)
    have : 2^32 ≤ 2 ^ UScalarTy.Usize.numBits := by
      have := UScalarTy.Usize_numBits_eq
      exact Nat.pow_le_pow_right (by decide) (by rw [this]; rcases System.Platform.numBits_eq with h | h <;> omega)
    omega
  have read_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U16) r.sec_shndx i = ok r.sec_shndx.val[i.val]? := rfl
  rw [read_,index_]
  simp only [bind_ok,bind_tc_ok]
  cases h : r.sec_shndx.val[2^32 - 1 - number p.out_sec]? with
  | none =>
    simp only [core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    fails
  | some x =>
    simp only [core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    exact Gives.ret fun i eq => by cases eq; rfl

/-- Where layout put an object's symbol. -/
structure Placed (r : Records (σ := σ)) (obj : ObjectFile) (s : bald_input_types.InputSymbolId) (sym : Sym) (index : Std.U16) (size : Std.U64) : Prop where
  absolute : sym.st_shndx = 0xfff1#u16 → index = 0xfff1#u16 ∧ size = sym.st_size
  inside : sym.st_shndx ≠ 0xfff1#u16 → ∃ n part places p, bald_input_types.SymbolId.index s.sym = ok n ∧ ObjectFile.sym_real_section obj n = ok (some part) ∧
    r.layout.sections.placements.val[number s.file]? = some places ∧ places.val[number part]? = some p ∧
    (2 < number p.out_sec → r.sec_shndx.val[2^32 - 1 - number p.out_sec]? = some index) ∧
    bald_layout_placement.Deletions.remap_size r.layout.relocations.deletions ⟨s.file,part⟩ sym.st_value sym.st_size = ok size

theorem placed (r : Records (σ := σ)) (obj : ObjectFile) (s : bald_input_types.InputSymbolId) (sym : Sym) :
    Gives (Records.span r obj s sym) fun x => ∀ index size, x = .Ok (index,size) → Placed r obj s sym index size := by
  unfold Records.span
  simp only [bald_elf_abi.Sym.is_abs,bind_ok,bind_tc_ok]
  split
  · rename_i abs_
    have abs_ : sym.st_shndx = 0xfff1#u16 := by
      have := of_decide_eq_true abs_; rw [this]; simp only [global_simps]
    refine Gives.ret fun index size eq => ?_
    cases eq
    exact ⟨fun _ => ⟨by simp only [global_simps],rfl⟩,fun no => absurd abs_ no⟩
  rename_i abs_
  have abs_ : sym.st_shndx ≠ 0xfff1#u16 := by
    intro same; apply abs_; apply decide_eq_true; rw [same]; simp only [global_simps]
  refine Gives.step fun n n_ => ?_
  refine Gives.step fun part found => ?_
  cases part with
  | none =>
    simp only [core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    fails
  | some part =>
  simp only [core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,
    bald_input_types.InputSectionId.new,bald_input_types.FileId.index,bald_input_types.SectionId.index,lift]
  refine Gives.step fun size sized => ?_
  rw [item,show (alloc.vec.Vec.deref r.layout.sections.placements).val = r.layout.sections.placements.val from Slice.from_val _ _]
  simp only [bind_ok,bind_tc_ok]
  cases places_ : r.layout.sections.placements.val[number s.file]? with
  | none => fails
  | some places =>
  simp only [bind_ok,bind_tc_ok,bald_layout_placement.Placements.get,show (UScalar.cast .Usize part : Std.Usize).val = part.val by simp]
  cases p_ : places.val[number part]? with
  | none => fails
  | some p =>
  simp only [bind_ok,bind_tc_ok]
  refine Gives.step fun x index_ => ?_
  cases x with
  | Err e =>
    simp only [bind_ok,bind_tc_ok]
    fails
  | Ok i =>
  simp only [bind_ok,bind_tc_ok]
  refine Gives.ret fun index size' eq => ?_
  cases eq
  exact ⟨fun yes => absurd yes abs_,fun _ => ⟨n,part,places,p,n_,found,places_,p_,fun whole => header r p whole _ index_ _ rfl,sized⟩⟩

/-- What a symbol that an object defines gets: its address, or its offset in thread-local storage. -/
def home (r : Records (σ := σ)) (gidx : GlobalId) (sym : Sym) : Std.U64 :=
  if sym.st_info &&& 15#u8 = 6#u8 ∧ sym.st_shndx ≠ 0xfff1#u16 then
    core.num.U64.wrapping_sub (value r gidx) ((r.layout.synthetic.tls.map (·.vaddr)).getD 0#u64)
  else value r gidx

theorem address_is (r : Records (σ := σ)) (gidx : GlobalId) (g : Global) (sym : Sym) (alias_ : Option Bool) :
    Records.address r gidx g sym none alias_ = ok (home r gidx sym) := by
  unfold Records.address
  have tls : core.option.Option.map_or Records.address.closure.Insts.CoreOpsFunctionFnOnceTupleTlsInfoU64 r.layout.synthetic.tls 0#u64 () =
      ok ((r.layout.synthetic.tls.map (·.vaddr)).getD 0#u64) := by
    cases r.layout.synthetic.tls <;> rfl
  have six : bald_elf_types.STT_TLS = 6#u8 := by simp only [global_simps]
  have abs_ : bald_elf_abi.SHN_ABS = 0xfff1#u16 := by simp only [global_simps]
  simp only [tls,value_is,bind_ok,bind_tc_ok,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false,core.option.Option.filter,
    bald_elf_abi.Sym.sym_type,bald_elf_abi.Sym.is_abs,bald_input_types.SymbolValue.resolved_value,six,abs_,home]
  by_cases a : sym.st_info &&& 15#u8 = 6#u8 <;> by_cases b : sym.st_shndx = 0xfff1#u16 <;> simp [a,b]

theorem object_is (r : Records (σ := σ)) (gidx : GlobalId) (g : Global) (plain : Plain r gidx) {s : bald_input_types.InputSymbolId} {obj : ObjectFile}
    (file : r.files.val[number s.file]? = some obj) {source : Sym} (symbol : obj.symbols.val[number s.sym]? = some source)
    (code : source.st_info &&& 15#u8 ≠ 10#u8) (own : bald_resolve_types.Resolution.is_defsym_alias r.resolution gidx = ok false) (alias_ : Option Bool) :
    Gives (Records.object r gidx g s alias_) fun x => ∀ info index size value, x = .Ok (info,index,size,value) →
      value = home r gidx source ∧ Placed r obj s source index size ∧
      ∃ i, bald_elf_types.plain_binding source.st_info r.layout.dynamic.gnu_unique = ok i ∧ Global.defined_info g i = ok info := by
  unfold Records.object
  have ten : bald_elf_types.STT_GNU_IFUNC = 10#u8 := by simp only [global_simps]
  simp only [bald_input_types.FileId.index,bald_input_types.SymbolId.index,lift,bind_ok,bind_tc_ok,item,file,symbol,
    core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context,core.result.Result.Insts.CoreOpsTry.branch]
  refine Gives.step fun x spanned => ?_
  cases x with
  | Err e =>
    simp only [bind_ok,bind_tc_ok]
    fails
  | Ok both =>
  obtain ⟨index,size⟩ := both
  simp only [bind_ok,bind_tc_ok,uncurry,bald_elf_abi.Sym.sym_type,ten,code,core.bool.Bool.then,decide_false,Bool.false_eq_true,ite_false,address_is]
  refine Gives.step fun i i_ => Gives.step fun info info_ => ?_
  simp only [got,plain.kind,bind_ok,bind_tc_ok]
  rw [show (if r.dynamic.lld = true then ok (size,info) else ok (size,info) : Result (Std.U64 × Std.U8)) = ok (size,info) by split <;> rfl]
  simp only [bind_ok,bind_tc_ok,core.option.Option.is_some_and,Bool.false_eq_true,ite_false,own]
  refine Gives.ret fun info' index' size' value' eq => ?_
  cases eq
  exact ⟨rfl,placed r obj s source _ spanned _ _ rfl,i,i_,info_⟩

/-- The row of a symbol that an object of the link defines. It is no IFUNC, and no script or option makes it an alias. -/
theorem defined (r : Records (σ := σ)) (gidx : GlobalId) (off : DynStringOffset) (g : Global) (plain : Plain r gidx)
    (at_ : r.resolution.globals.val[number gidx]? = some g) {s : bald_input_types.InputSymbolId} (def_ : g.def = .Section s) {obj : ObjectFile}
    (file : r.files.val[number s.file]? = some obj) {source : Sym} (symbol : obj.symbols.val[number s.sym]? = some source)
    (code : source.st_info &&& 15#u8 ≠ 10#u8) (own : bald_resolve_types.Resolution.is_defsym_alias r.resolution gidx = ok false) :
    Gives (Records.entry r gidx off) fun x => ∀ sym, x = .Ok sym →
      sym.st_name = off ∧ sym.st_other = g.visibility ∧ sym.st_value = home r gidx source ∧ Placed r obj s source sym.st_shndx sym.st_size ∧
      ∃ info, bald_elf_types.plain_binding source.st_info r.layout.dynamic.gnu_unique = ok info ∧ Global.defined_info g info = ok sym.st_info := by
  refine Gives.imp (row off plain at_) fun x made sym eq => ?_
  obtain ⟨info,index,size,value',fields_,rfl⟩ := made sym eq
  unfold Records.fields at fields_
  obtain ⟨⟨alias_,_⟩,_,fields_⟩ := PartialLoop.bound fields_
  simp only [def_,uncurry] at fields_
  obtain ⟨x',ran,fields_⟩ := PartialLoop.bound fields_
  cases x' with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at fields_
  | Ok all =>
    obtain rfl : all = (info,index,size,value') := by simpa [core.result.Result.Insts.CoreOpsTry.branch] using fields_
    obtain ⟨a,b,c⟩ := object_is r gidx g plain file symbol code own alias_ _ ran _ _ _ _ rfl
    exact ⟨rfl,rfl,a,b,c⟩

#print axioms imported
#print axioms placed
#print axioms defined
end DynamicRows
