import SymbolRows
import LinkDemandRowsMir

open Aeneas Aeneas.Std Result bald_elf_replace_symtab definition
namespace LinkDemand.Rows.Extracted
abbrev Input := bald_elf_replace_elf.Symbol

def project (s : Input) : Symbol :=
  ⟨s.name.val,s.info.val,s.other.val,s.shndx.val,s.value.val,s.size.val⟩

def result : core.result.Result (Input × Input) Str → Option (Symbol × Symbol)
  | .Ok (a,b) => some (project a,project b)
  | .Err _ => none

/- For arbitrary pins, body sizes, jump sizes and deterministic section
lookups. Includes the refusal on overflowing body address. -/
set_option maxHeartbeats 2000000 in
theorem rows {F G : Type}
    (fetch : core.ops.function.Fn F Std.U64 Std.U32)
    (tls : core.ops.function.FnOnce G Std.U64 (core.result.Result (Std.U64 × Std.U32) Str))
    (d : Definition) (offset : Std.U32) (jump : Std.U64) (get : F) (other : G)
    (lookup : Nat → Nat)
    (reads : ∀ a, ∃ j, fetch.call get a = ok j ∧ j.val = lookup a.val)
    (nonlocal : d.symbol.info.val / 16 ≠ 0) (ordinary : d.symbol.info.val % 16 ≠ 6) :
    Definition.rows fetch tls d offset jump get other ⦃ r =>
      result r = publish lookup (project d.symbol) offset.val d.base.val d.value.val jump.val ⦄ := by
  let bind := (⟨d.symbol.info.bv.ushiftRight 4⟩ : Std.U8)
  have shift : d.symbol.info >>> 4#i32 = ok bind := rfl
  have bound : bind.val = d.symbol.info.val / 16 := by
    change (d.symbol.info.bv >>> 4).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl
  have mask : (d.symbol.info &&& 15#u8).val = d.symbol.info.val % 16 := by
    change d.symbol.info.val &&& (2^4-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have visible : (bind != bald_elf_types.STB_LOCAL) = true := by
    rw [bne_iff_ne,bald_elf_types.STB_LOCAL]
    exact fun h => nonlocal (bound.symm.trans (congrArg UScalar.val h))
  have notTls : (d.symbol.info &&& 15#u8) ≠ bald_elf_types.STT_TLS := by
    rw [bald_elf_types.STT_TLS]
    exact fun h => ordinary (mask.symm.trans (congrArg UScalar.val h))
  have func : (d.symbol.info &&& 15#u8) = bald_elf_types.STT_FUNC ↔ d.symbol.info.val % 16 = 2 := by
    rw [bald_elf_types.STT_FUNC,← mask]
    exact ⟨congrArg UScalar.val, fun h => UScalar.eq_of_val_eq h⟩
  obtain ⟨j,call,idx⟩ := reads d.value
  simp only [Definition.rows,bald_elf_replace_elf.Symbol.kind,bald_elf_replace_elf.Symbol.binding,
    notTls,↓reduceIte,shift,visible,call,lift,bind_ok]
  have sum := Std.U64.checked_add_bv_spec d.base d.symbol.value
  cases add : Std.U64.checked_add d.base d.symbol.value with
  | none =>
    rw [add] at sum
    change Std.U64.max < d.base.val + d.symbol.value.val at sum
    rw [Std.U64.max_eq] at sum
    have bad : ¬ d.base.val + d.symbol.value.val < 18446744073709551616 := by omega
    simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      result,publish,project,bad]
  | some b =>
    rw [add] at sum
    obtain ⟨cap,eq,_⟩ := sum
    rw [Std.U64.max_eq] at cap
    have fits : d.base.val + d.symbol.value.val < 18446744073709551616 := by omega
    obtain ⟨k,resolve,sec⟩ := reads b
    have pinEq : d.value = b ↔ d.value.val = b.val :=
      ⟨congrArg UScalar.val,UScalar.eq_of_val_eq⟩
    simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok,resolve,SpanBodySize.ordinary,SpanJumpSize.exported,func,bne_iff_ne,
      ne_eq,pinEq]
    split_ifs <;> simp_all [result,project,publish]
#print axioms rows
end LinkDemand.Rows.Extracted
