import WasmRelocField
import WasmLinkReloc
import Mathlib.Tactic.IntervalCases

/-! The tables of relocation types in Bald and in the Lean linker agree. -/
open Aeneas Aeneas.Std Result bald_wasm_reloc_field
namespace WasmField

/-- Bald's name for a field. -/
def encoding (f : WasmLink.Field) : RelocEncoding :=
  match f.leb, f.wide with
  | false, false => .Fixed32
  | false, true => .Fixed64
  | true, false => .Leb32
  | true, true => .Leb64

/-- The number of a kind of symbol in an object file. -/
def symbol : WasmLink.SymbolKind → Std.U8
  | .func => 0#u8
  | .data => 1#u8
  | .global => 2#u8
  | .section_ => 3#u8
  | .tag => 4#u8
  | .table => 5#u8

theorem known {k : Nat} {r : WasmLink.Rule} (h : WasmLink.rule k = some r) : k < 28 := by
  by_contra big
  unfold WasmLink.rule at h
  split at h <;> first | omega | simp at h

theorem literal {kind : Std.U8} {k : Nat} (h : kind.val = k) : kind = ⟨BitVec.ofNat 8 k⟩ := by
  subst h
  exact (UScalar.eq_equiv_bv_eq _ _).mpr (BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt kind.bv.isLt).symm)

/-- Prove a fact about each relocation type by evaluating both tables. -/
macro "each_kind" kind:ident h:ident : tactic => `(tactic| (
  have small := known $h
  generalize same : ($kind : Std.U8).val = k at $h:ident small
  have number := literal same
  subst number
  clear same
  interval_cases k <;> (have row := Option.some.inj $h; subst row)))

theorem encoding_ok {kind : Std.U8} {r : WasmLink.Rule} (h : WasmLink.rule kind.val = some r) :
    RelocEncoding.for_kind kind = ok (encoding r.field) := by
  each_kind kind h <;> rfl

/-- Block types and heap types read a type index as a signed number. -/
theorem signed_ok {kind : Std.U8} {r : WasmLink.Rule} (h : WasmLink.rule kind.val = some r) :
    signed kind = ok (r.field.leb && (r.field.signed || decide (kind.val = 6))) := by
  each_kind kind h <;> rfl

/-- What a relocation record holds and may name. -/
theorem operand_ok {kind : Std.U8} {r : WasmLink.Rule} (h : WasmLink.rule kind.val = some r) :
    ∃ o, Operand.decode kind = ok (some o) ∧
      Operand.addend o = ok (if r.adds then if r.field.wide then .Bits64 else .Bits32 else .Absent) ∧
      (r.accepts none = true ↔ o = .Type) ∧ ∀ s, Operand.accepts o (symbol s) = ok (r.accepts (some s)) := by
  each_kind kind h <;>
    exact ⟨_,rfl,rfl,⟨fun h => by first | rfl | exact absurd h (by decide),
      fun h => by first | rfl | cases h⟩,fun s => by cases s <;> rfl⟩

/-- Bald refuses every other type. -/
theorem operand_none {kind : Std.U8} (h : WasmLink.rule kind.val = none) : Operand.decode kind = ok none := by
  have large : 28 ≤ kind.val := by
    by_contra small
    generalize kind.val = k at h small
    interval_cases k <;> simp [WasmLink.rule] at h
  have top : kind.val < 256 := kind.bv.isLt
  generalize same : kind.val = k at large top
  have number := literal same
  subst number
  clear same h
  interval_cases k <;> rfl

theorem module_relative_ok {kind : Std.U8} {r : WasmLink.Rule} (h : WasmLink.rule kind.val = some r) :
    module_relative kind = ok (decide (r.value ∈
      [.slotFromBase,.addressFromBase,.threadOffset,.distance])) := by
  each_kind kind h <;> rfl

#print axioms encoding_ok
#print axioms signed_ok
#print axioms operand_ok
#print axioms operand_none
#print axioms module_relative_ok

end WasmField
