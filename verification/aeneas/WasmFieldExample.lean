import WasmFieldKinds
import WasmFieldRange
import WasmFieldRead

/-! Address 66560 and slot 3 in fields of a wasm32 link, so that the assumptions of the proofs about fields hold together. -/
open Aeneas Aeneas.Std Result bald_wasm_reloc_field
namespace WasmFieldExample
open WasmField

/-- The rules of R_WASM_MEMORY_ADDR_SLEB and R_WASM_TABLE_INDEX_REL_SLEB. -/
def pointer : WasmLink.Rule := ⟨.address, WasmLink.sleb32, .pointer, [.data], true⟩
def relative : WasmLink.Rule := ⟨.slotFromBase, WasmLink.sleb32, .pointer, [.func], false⟩

theorem pointer_known : WasmLink.rule (4#u8 : Std.U8).val = some pointer := rfl
theorem relative_known : WasmLink.rule (12#u8 : Std.U8).val = some relative := rfl

def field : Slice Std.U8 := .from [128#u8, 128#u8, 128#u8, 128#u8, 0#u8] (by simp; scalar_tac)
theorem field_width : field.val.length = 5 := by rw [show field.val = [128#u8, 128#u8, 128#u8, 128#u8, 0#u8] from Slice.from_val _ _]; rfl

/-- The address is accepted and stored, and read back as a number whose shortest form is the Lean linker's. -/
theorem address_back : ∃ v out m, address 4#u8 66560#i128 4294967295#u64 = ok (some v) ∧ store 4#u8 field v = ok (.Ok (), out) ∧
    bytes out.val = pointer.field.encode 66560 ∧ read_leb 4#u8 out = ok (some m) ∧ shortest m = pointer.short 66560 ∧
    value m = pointer.field.number 66560 ∧ pointer.field.read (bytes out.val) = some (pointer.field.number 66560) := by
  have limit : Limit false 4294967295#u64 := by unfold Limit; rfl
  have six : (4#u8 : Std.U8).val = 6 → False := by decide
  obtain ⟨v, number, run⟩ := address_ok 66560#i128 pointer_known (by decide) limit
  rw [ite_eq_left ⟨by decide, fun h => absurd h (by decide)⟩] at run
  obtain ⟨-, out, put, same⟩ := memory_field 66560#i128 pointer_known (by decide) limit field_width run
  obtain ⟨m, read, short⟩ := read_leb_short 66560 pointer_known rfl (fun h => (six h).elim) same
  obtain ⟨m', read', is⟩ := read_leb_store 66560 pointer_known rfl field_width number (fun h => (six h).elim) put
  obtain ⟨out', put', -, back⟩ := store_reads (field := field) 66560 pointer_known field_width number (fun h => (six h).elim)
  rw [put] at put'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective put')
  rw [read] at read'
  obtain rfl := Option.some.inj (Result.ok_injective read')
  exact ⟨v, out, m, run, put, same, read, short, is, back⟩

/-- The table of this module starts at slot 1, so slot 3 is its third. -/
theorem slot_stored : ∃ v out, slot 12#u8 3#u64 1#u64 = ok v ∧ store 12#u8 field v = ok (.Ok (), out) ∧ bytes out.val = relative.field.encode 2 :=
  slot_field { slot := 3, tableBase := 1 } relative_known (by decide) rfl rfl field_width

/-- `write` takes the address, but not a number of 33 bits. -/
theorem written : (∃ out, write 4#u8 field 66560#u64 = ok (.Ok (), out) ∧ bytes out.val = pointer.field.encode 66560) ∧
    ∃ e, write 4#u8 field 4294967296#u64 = ok (.Err e, field) := by
  have six : (4#u8 : Std.U8).val = 6 → False := by decide
  have fits := write_field (field := field) (v := 66560#u64) pointer_known fun h => (six h).elim
  have large := write_field (field := field) (v := 4294967296#u64) pointer_known fun h => (six h).elim
  rw [ite_eq_left ⟨field_width, by decide⟩] at fits
  rw [ite_eq_right (by decide)] at large
  exact ⟨fits, large⟩

/-- A record with the address names data and states an addend. No type is 28. -/
theorem operands : (∃ o, Operand.decode 4#u8 = ok (some o) ∧ Operand.addend o = ok .Bits32 ∧ Operand.accepts o 1#u8 = ok true ∧
      Operand.accepts o 0#u8 = ok false) ∧ Operand.decode 28#u8 = ok none ∧ module_relative 4#u8 = ok false ∧ module_relative 12#u8 = ok true := by
  obtain ⟨o, run, size, -, names⟩ := operand_ok pointer_known
  exact ⟨⟨o, run, size, names .data, names .func⟩, operand_none rfl, module_relative_ok pointer_known, module_relative_ok relative_known⟩

#print axioms address_back
#print axioms slot_stored
#print axioms written
#print axioms operands

end WasmFieldExample
