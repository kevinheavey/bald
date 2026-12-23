import ElfReplaceSymtab
import Straight

/-! The rows which a relink publishes for a definition. The ordinary symbol describes the body where it is now. The
exported one keeps the address that other objects use, and covers only the jump there if a function has moved. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_elf_replace_symtab.definition
set_option linter.unusedSimpArgs false

abbrev Sym := bald_elf_replace_elf.Symbol

def bind (s : Sym) : Nat := s.info.val / 16
def kind (s : Sym) : Nat := s.info.val % 16

/-- What a definition needs to be published. -/
structure Publishes (s : Sym) (addresses : Slice (Option Std.U64)) (live : Slice Bool) (term : Slice Std.U8)
    (owner : Option Std.U64) (base value : Std.U64) : Prop where
  defined : s.shndx.val ≠ 0 ∧ s.shndx.val < 65280
  ordinary : kind s ≠ 3 ∧ kind s ≠ 4
  placed : addresses.val[s.shndx.val]? = some (some base)
  live : live.val[s.shndx.val]? = some true
  named : term.val ≠ [] ∧ ¬ [46#u8,76#u8] <+: term.val
  address : if bind s = 0 then value.val = base.val + s.value.val else owner = some value

private theorem binding_val (s : Sym) : ∃ b, bald_elf_replace_elf.Symbol.binding s = ok b ∧ b.val = bind s := by
  refine ⟨_,Straight.shr s.info 4#i32 (by decide),?_⟩
  change (s.info.bv >>> 4).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl

private theorem kind_val (s : Sym) : ∃ k, bald_elf_replace_elf.Symbol.kind s = ok k ∧ k.val = kind s := by
  refine ⟨_,rfl,?_⟩
  change (s.info.bv &&& 15#8).toNat = _
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 4

private theorem in_section_val (s : Sym) :
    bald_elf_replace_elf.Symbol.in_section s = ok (decide (s.shndx.val ≠ 0 ∧ s.shndx.val < 65280)) := by
  have a : (core.convert.num.FromU32U16.from bald_elf_types.SHN_UNDEF).val = 0 := by
    rw [bald_elf_types.SHN_UNDEF]; rfl
  have b : (core.convert.num.FromU32U16.from bald_elf_types.SHN_LORESERVE).val = 65280 := by
    rw [bald_elf_types.SHN_LORESERVE]; rfl
  simp only [bald_elf_replace_elf.Symbol.in_section,lift,bind_ok]
  by_cases z : s.shndx.val = 0
  · have : s.shndx = core.convert.num.FromU32U16.from bald_elf_types.SHN_UNDEF := UScalar.eq_of_val_eq (z.trans a.symm)
    simp [this,a]
  · have : s.shndx ≠ core.convert.num.FromU32U16.from bald_elf_types.SHN_UNDEF := fun e => z (by rw [e,a])
    simp [this,z,UScalar.lt_equiv,b]

private theorem prefixed (s : Slice Std.U8) :
    core.slice.Slice.starts_with core.cmp.PartialEqU8 s (Array.make 2#usize [46#u8,76#u8]).to_slice =
      ok (decide ([46#u8,76#u8] <+: s.val)) := by
  rw [core.slice.Slice.starts_with_u8]
  refine congrArg ok (Bool.eq_iff_iff.mpr ?_)
  have inj : Function.Injective (List.map (UScalar.val (ty := .U8))) :=
    List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)
  refine List.isPrefixOf_iff_prefix.trans (Iff.trans ?_ decide_eq_true_iff.symm)
  change List.map UScalar.val [46#u8,76#u8] <+: List.map UScalar.val s.val ↔ _
  refine List.prefix_iff_eq_take.trans (Iff.trans ?_ List.prefix_iff_eq_take.symm)
  rw [List.length_map,← List.map_take]
  exact inj.eq_iff

private theorem added (a b : Std.U64) :
    (∃ c, U64.checked_add a b = some c ∧ c.val = a.val + b.val) ∨
      U64.checked_add a b = none ∧ 2^64 ≤ a.val + b.val := by
  have spec := Std.U64.checked_add_bv_spec a b
  cases h : U64.checked_add a b with
  | none => right; rw [h] at spec; refine ⟨rfl,?_⟩; scalar_tac
  | some c => left; rw [h] at spec; exact ⟨c,rfl,spec.2.1⟩

/-- Run the first step of a computation whose result is wanted. -/
private theorem after {α β : Type} {m : Result α} {f : α → Result β} {x : α} {q : β → Prop} (run : m = ok x)
    (rest : ∃ r, f x = ok r ∧ q r) : ∃ r, (do let y ← m; f y) = ok r ∧ q r := by
  subst run; simpa only [bind_ok,bind_tc_ok] using rest

variable {N P F T : Type}

/-- Exactly a live definition with a name and an address is published. -/
theorem located (names : core.ops.function.FnOnce N Unit (Slice Std.U8))
    (pins : core.ops.function.FnOnce P (Slice Std.U8) (Option Std.U64)) (s : Sym) (addresses : Slice (Option Std.U64))
    (live : Slice Bool) (n : N) (p : P) (term : Slice Std.U8) (owner : Option Std.U64)
    (named : names.call_once n () = ok term) (owned : pins.call_once p term = ok owner) :
    ∃ r, locate names pins s addresses live n p = ok r ∧ match r with
      | .Ok (some d) => d.symbol = s ∧ d.name = term ∧ Publishes s addresses live term owner d.base d.value
      | .Ok none => ∀ base value, ¬ Publishes s addresses live term owner base value
      | .Err _ => live.val.length ≤ s.shndx.val ∨
          ∃ base, addresses.val[s.shndx.val]? = some (some base) ∧ 2^64 ≤ base.val + s.value.val := by
  obtain ⟨k,kindRun,kindVal⟩ := kind_val s
  obtain ⟨b,bindRun,bindVal⟩ := binding_val s
  have index : (UScalar.cast .Usize s.shndx).val = s.shndx.val := by simp
  simp only [locate,in_section_val,kindRun,bind_ok,bind_tc_ok,lift]
  by_cases inside : s.shndx.val ≠ 0 ∧ s.shndx.val < 65280
  swap
  · simp only [inside,decide_false,Bool.false_eq_true,ite_false]
    exact ⟨_,rfl,fun _ _ h => inside h.defined⟩
  simp only [inside,ne_eq,not_false_eq_true,and_self,decide_true,ite_true]
  refine after (x := decide (k.val = 3 ∨ k.val = 4)) (by
    split
    · rfl
    · rfl
    · rename_i a b
      have : ¬ (k.val = 3 ∨ k.val = 4) := by
        rintro (h | h)
        · exact b (UScalar.eq_of_val_eq h)
        · exact a (UScalar.eq_of_val_eq h)
      simp [this]) ?_
  by_cases special : k.val = 3 ∨ k.val = 4
  · simp only [special,decide_true,ite_true]
    refine ⟨_,rfl,fun _ _ h => ?_⟩
    have := h.ordinary; omega
  have place : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option Std.U64)) addresses
      (UScalar.cast .Usize s.shndx) = ok addresses.val[s.shndx.val]? := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,index]
  have alive : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Bool) live
      (UScalar.cast .Usize s.shndx) = ok live.val[s.shndx.val]? := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,index]
  simp only [special,decide_false,Bool.false_eq_true,ite_false,place,alive,core.option.Option.copied,
    core.option.OptionOption.flatten,bind_ok,bind_tc_ok]
  rcases found : addresses.val[s.shndx.val]?.join with _ | base
  · refine ⟨_,rfl,fun _ _ h => ?_⟩
    rw [h.placed] at found; cases found
  have placed : addresses.val[s.shndx.val]? = some (some base) := Option.join_eq_some_iff.mp found
  dsimp only
  rcases state : live.val[s.shndx.val]? with _ | on
  · simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨_,rfl,.inl (List.getElem?_eq_none_iff.mp state)⟩
  simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
  cases on with
  | false =>
    refine ⟨_,rfl,fun _ _ h => ?_⟩
    have := h.live; rw [state] at this; cases this
  | true =>
  simp only [named,prefixed,core.slice.Slice.is_empty,bind_ok,bind_tc_ok,ite_true]
  by_cases none_ : term.val = []
  · have : term.length = 0 := by simp [Slice.length,none_]
    simp only [this,decide_true,ite_true]
    exact ⟨_,rfl,fun _ _ h => h.named.1 none_⟩
  have size : ¬ term.length = 0 := by simpa [Slice.length] using none_
  simp only [size,decide_false,Bool.false_eq_true,ite_false]
  by_cases dot : [46#u8,76#u8] <+: term.val
  · simp only [dot,decide_true,ite_true]
    exact ⟨_,rfl,fun _ _ h => h.named.2 dot⟩
  simp only [dot,decide_false,Bool.false_eq_true,ite_false,bindRun,bind_ok,bind_tc_ok]
  have ordinary : kind s ≠ 3 ∧ kind s ≠ 4 := by omega
  by_cases here : b = bald_elf_types.STB_LOCAL
  · have zero : bind s = 0 := by rw [← bindVal,here,bald_elf_types.STB_LOCAL]; rfl
    simp only [here,ite_true]
    rcases added base s.value with ⟨c,sum,val⟩ | ⟨sum,over⟩
    · simp only [sum,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
      exact ⟨_,rfl,rfl,rfl,inside,ordinary,placed,state,⟨none_,dot⟩,by simp only [zero,ite_true]; exact val⟩
    · simp only [sum,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨_,rfl,.inr ⟨base,placed,over⟩⟩
  · have more : bind s ≠ 0 := fun z => here (UScalar.eq_of_val_eq (by rw [bindVal,z,bald_elf_types.STB_LOCAL]; rfl))
    simp only [here,ite_false,owned,bind_ok,bind_tc_ok]
    cases owner with
    | none =>
      refine ⟨_,rfl,fun _ _ h => ?_⟩
      have := h.address; simp [more] at this
    | some v => exact ⟨_,rfl,rfl,rfl,inside,ordinary,placed,state,⟨none_,dot⟩,by simp only [more,ite_false]⟩

/-- The ordinary row follows the body. The exported row keeps the address that the owner of the name has. If a function
has moved away from there, it covers just the jump that stands in for it. -/
theorem rows_exact (sections : core.ops.function.Fn F Std.U64 Std.U32)
    (thread : core.ops.function.FnOnce T Std.U64 (core.result.Result (Std.U64 × Std.U32) Str)) (d : Definition)
    (offset : Std.U32) (thunk : Std.U64) (f : F) (t : T) (sec : Std.U64 → Std.U32)
    (found : ∀ x, sections.call f x = ok (sec x)) (data : kind d.symbol ≠ 6)
    (own : bind d.symbol = 0 → d.value.val = d.base.val + d.symbol.value.val) :
    ∃ r, Definition.rows sections thread d offset thunk f t = ok r ∧ match r with
      | .Ok (ordinary,exported) => ∃ body : Std.U64, body.val = d.base.val + d.symbol.value.val ∧
          ordinary = { d.symbol with «name» := offset, shndx := sec body, value := body } ∧
          exported = { d.symbol with
            «name» := offset, shndx := sec d.value, value := d.value
            size := if kind d.symbol = 2 ∧ d.value ≠ body then thunk else d.symbol.size }
      | .Err _ => 2^64 ≤ d.base.val + d.symbol.value.val := by
  obtain ⟨k,kindRun,kindVal⟩ := kind_val d.symbol
  obtain ⟨b,bindRun,bindVal⟩ := binding_val d.symbol
  have other : k ≠ bald_elf_types.STT_TLS := by
    intro e; apply data; rw [← kindVal,e,bald_elf_types.STT_TLS]; rfl
  simp only [Definition.rows,kindRun,other,found,bindRun,bind_ok,bind_tc_ok,ite_false,lift]
  by_cases here : b = bald_elf_types.STB_LOCAL
  · have zero : bind d.symbol = 0 := by rw [← bindVal,here,bald_elf_types.STB_LOCAL]; rfl
    simp only [here,bne_self_eq_false,Bool.false_eq_true,ite_false]
    exact ⟨_,rfl,d.value,own zero,rfl,by simp⟩
  · simp only [here,bne_iff_ne,ne_eq,not_false_eq_true,ite_true]
    rcases added d.base d.symbol.value with ⟨c,sum,val⟩ | ⟨sum,over⟩
    · simp only [sum,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
      by_cases stay : d.value = c
      · simp only [stay,not_true,ite_false]
        exact ⟨_,rfl,c,val,rfl,by simp⟩
      · simp only [stay,not_false_eq_true,ite_true,found,SpanBodySize.ordinary,SpanJumpSize.exported,kindRun,bind_ok,bind_tc_ok]
        by_cases code : k = bald_elf_types.STT_FUNC
        · have two : kind d.symbol = 2 := by rw [← kindVal,code,bald_elf_types.STT_FUNC]; rfl
          simp only [code,ite_true]
          exact ⟨_,rfl,c,val,rfl,by simp [two,stay]⟩
        · have two : kind d.symbol ≠ 2 := fun e => code (UScalar.eq_of_val_eq (by rw [kindVal,e,bald_elf_types.STT_FUNC]; rfl))
          simp only [code,ite_false]
          exact ⟨_,rfl,c,val,rfl,by simp [two]⟩
    · simp only [sum,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨_,rfl,over⟩

#print axioms located
#print axioms rows_exact
end bald_elf_replace_symtab.definition
