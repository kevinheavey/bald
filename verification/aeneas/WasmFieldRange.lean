import WasmFieldWrite

/-! `address` and `slot` accept exactly the numbers that the Lean linker
accepts, and `store` then leaves the field that the Lean linker would. -/
open Aeneas Aeneas.Std Result bald_wasm_reloc_field
namespace WasmField
set_option linter.unusedSimpArgs false

/-- The largest address, as Bald passes it. -/
def Limit (memory64 : Bool) (limit : Std.U64) : Prop :=
  limit.val = if memory64 then 2^64-1 else 2^32-1

private theorem inside (lo hi n : Std.I128) :
    (do
      let ri ← core.ops.range.RangeInclusive.new lo hi
      core.ops.range.RangeInclusive.contains core.cmp.PartialOrdI128
        core.cmp.PartialOrdI128 core.cmp.PartialOrdI128 ri n) =
      ok (decide (lo.val ≤ n.val ∧ n.val ≤ hi.val)) := by
  by_cases l : lo.val ≤ n.val <;>
    simp [core.ops.range.RangeInclusive.new,core.ops.range.RangeInclusive.contains,
      core.cmp.impls.PartialOrdI128.le,l]

private theorem low (n : Std.I128) : ((IScalar.hcast .U64 n).val : Int) = n.val % 2^64 := by
  rw [IScalar.hcast_val_eq]
  change ((n.val % 2^64).toNat : Int) = _
  omega

private theorem from_val (v : Std.U64) : (core.convert.num.FromI128U64.from v).val = v.val := by
  simp

private theorem some_if (v : Std.U64) {q p : Prop} [Decidable q] [Decidable p] (h : q ↔ p) :
    (if decide q then ok (some v) else ok none) = ok (if p then some v else none) := by
  by_cases x : p <;> simp [x,h]

private theorem some_always (v : Std.U64) {p : Prop} [Decidable p] (h : p) :
    ok (some v) = ok (if p then some v else none) := by
  simp [h]

/-- A type whose number comes from an address in memory. -/
def Memory (r : WasmLink.Rule) : Prop :=
  r.value ∈ [.address,.addressFromBase,.threadOffset,.distance]

instance (r : WasmLink.Rule) : Decidable (Memory r) := inferInstanceAs (Decidable (_ ∈ _))

/-- Bald and the Lean linker accept the same numbers, but Bald also refuses
a 64-bit offset in a 32-bit memory that no address reaches. -/
theorem address_ok {kind : Std.U8} {r : WasmLink.Rule} {memory64 : Bool} {limit : Std.U64} (n : Std.I128)
    (known : WasmLink.rule kind.val = some r) (memory : Memory r) (top : Limit memory64 limit) :
    ∃ v : Std.U64, (v.val : Int) = n.val % 2^64 ∧ address kind n limit =
      ok (if r.fits memory64 n.val = true ∧ (kind.val = 14 → n.val ≤ limit.val) then some v else none) := by
  refine ⟨IScalar.hcast .U64 n,low n,?_⟩
  have wide : (limit > 4294967295#u64) ↔ memory64 = true := by
    change 4294967295 < limit.val ↔ _
    unfold Limit at top
    cases memory64 <;> simp [top]
  each_kind kind known
  all_goals try exact absurd memory (by decide)
  all_goals
    unfold address
    have limit_val : (core.convert.num.FromI128U64.from limit).val = limit.val := from_val limit
    unfold Limit at top
    have a : (0#i128 : Std.I128).val = 0 := rfl
    have b : (4294967295#i128 : Std.I128).val = 4294967295 := rfl
    have c : ((-2147483648)#i128 : Std.I128).val = -2147483648 := rfl
    cases memory64 <;>
      simp only [inside,lift,bind_ok,wide,Bool.false_eq_true,ite_true,ite_false,a,b,c,limit_val] at top ⊢ <;>
      first
      | apply some_if
      | apply some_always
      | (simp; rfl)
    all_goals
      simp [WasmLink.Rule.fits,WasmLink.Field.number,WasmLink.wrap,WasmLink.Field.bits,WasmLink.uleb32,
        WasmLink.sleb32,WasmLink.u32,WasmLink.s32,WasmLink.uleb64,WasmLink.sleb64,WasmLink.u64,WasmLink.s64,top]
    all_goals omega

/-- An accepted number goes into its field as the Lean linker would put it. -/
theorem memory_field {kind : Std.U8} {field : Slice Std.U8} {r : WasmLink.Rule} {memory64 : Bool}
    {limit v : Std.U64} (n : Std.I128) (known : WasmLink.rule kind.val = some r) (memory : Memory r)
    (top : Limit memory64 limit) (len : field.val.length = r.field.width)
    (run : address kind n limit = ok (some v)) :
    r.fits memory64 n.val = true ∧
      ∃ out, store kind field v = ok (.Ok (),out) ∧ bytes out.val = r.field.encode n.val := by
  obtain ⟨w,value,same⟩ := address_ok n known memory top
  rw [run] at same
  simp only [Result.ok.injEq] at same
  split at same
  next fits =>
    obtain rfl := Option.some.inj same
    refine ⟨fits.1,store_field n.val known len value fun six => ?_⟩
    rw [six] at known
    have row := Option.some.inj known
    exact absurd (row ▸ memory) (by decide)
  next => cases same

/-- The place of a function in the table, from the start of this module's
part of it for a relative type. -/
theorem slot_ok {kind : Std.U8} {r : WasmLink.Rule} (m : WasmLink.Meaning) {s base : Std.U64}
    (known : WasmLink.rule kind.val = some r) (table : r.value ∈ [.slot,.slotFromBase])
    (hs : m.slot = s.val) (hb : m.tableBase = base.val) :
    ∃ v, slot kind s base = ok v ∧ (v.val : Int) = r.value.compute m 0 % 2^64 := by
  have sub : ((core.num.U64.wrapping_sub s base).val : Int) = ((s.val : Int) - base.val) % 2^64 := by
    have := s.hBounds
    have := base.hBounds
    rw [core.num.U64.wrapping_sub_val_eq]
    scalar_tac
  have small : (s.val : Int) = s.val % 2^64 := by
    have : s.val < 2^64 := s.hBounds
    omega
  each_kind kind known
  all_goals first
    | exact absurd table (by decide)
    | exact ⟨s,by simp [slot],by simpa [WasmLink.Value.compute,hs] using small⟩
    | exact ⟨core.num.U64.wrapping_sub s base,by simp [slot],by simpa [WasmLink.Value.compute,hs,hb] using sub⟩

/-- A table slot goes into its field as the Lean linker would put it. -/
theorem slot_field {kind : Std.U8} {field : Slice Std.U8} {r : WasmLink.Rule} (m : WasmLink.Meaning)
    {s base : Std.U64} (known : WasmLink.rule kind.val = some r) (table : r.value ∈ [.slot,.slotFromBase])
    (hs : m.slot = s.val) (hb : m.tableBase = base.val) (len : field.val.length = r.field.width) :
    ∃ v out, slot kind s base = ok v ∧ store kind field v = ok (.Ok (),out) ∧
      bytes out.val = r.field.encode (r.value.compute m 0) := by
  obtain ⟨v,run,value⟩ := slot_ok m known table hs hb
  obtain ⟨out,put,same⟩ := store_field _ known len value (by
    intro six
    rw [six] at known
    have row := Option.some.inj known
    exact absurd (row ▸ table) (by decide))
  exact ⟨v,out,run,put,same⟩

#print axioms address_ok
#print axioms slot_ok
#print axioms memory_field
#print axioms slot_field

end WasmField
