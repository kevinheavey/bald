import LinkSlotLookup
import Straight

/-! The ordinary case of global_slot in both code generations.
The reference slot proofs use checked shifts and products. -/
open Aeneas Aeneas.Std Result Slots Slots.bald_input_types Slots.bald_resolve_types
open LinkReference.Slots
namespace DriverProductionApplyValue
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def swept (c : FileSymbolContext) (id : GlobalId) : Bool :=
  c.resolution.gc_dead_globals.val[(index id).val / 64]?.any fun x =>
    x.val &&& 2^((index id).val % 64) != 0

set_option linter.unusedSimpArgs false in
theorem mask (wide : Bool) (c : FileSymbolContext) (id : GlobalId) (q : Std.Usize)
    (val : q.val = (index id).val / 64) :
    core.option.Option.is_some_and
      (global_slot.closure.Insts.CoreOpsFunctionFnOnceTupleShared5U64Bool wide false)
      c.resolution.gc_dead_globals.val[q.val]? id = ok (swept c id) := by
  rw [swept,← val]
  cases c.resolution.gc_dead_globals.val[q.val]? with
  | none => rfl
  | some x =>
    obtain ⟨i,rem,eq⟩ := Straight.result (UScalar.rem_spec (index id) (y := 64#usize) (by decide))
    change i.val = (index id).val % 64 at eq
    have lt : i.val < 64 := by omega
    obtain ⟨b,shift,bits,_⟩ := Straight.result (Std.U64.ShiftLeft_spec 1#u64 i lt)
    have wrap : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 i) = b := by
      have amount : (UScalar.cast .U32 i).val % UScalarTy.U64.numBits = i.val := by
        rw [UScalarTy.U64_numBits_eq,UScalar.cast_val_eq,
          Nat.mod_eq_of_lt (show i.val < 2^UScalarTy.U32.numBits by simp; omega),Nat.mod_eq_of_lt lt]
      change UScalar.shiftLeft 1#u64 i.val = _ at shift
      rw [UScalar.shiftLeft,ite_eq_left (show i.val < UScalarTy.U64.numBits from lt)] at shift
      simp only [ok.injEq] at shift
      rw [← shift]
      apply (UScalar.eq_equiv_bv_eq _ _).mpr
      rw [Std.U64.wrapping_shl,UScalar.wrapping_shl_bv_eq,amount]
    rw [U64.size,U64.numBits] at bits
    change b.val = (1 <<< i.val : Nat) % 2^64 at bits
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (a := 2) (by decide) lt)] at bits
    change global_slot.closure.Insts.CoreOpsFunctionFnOnceTupleShared5U64Bool.call_once
      wide false id x = ok (x.val &&& 2^((index id).val % 64) != 0)
    simp [global_slot.closure.Insts.CoreOpsFunctionFnOnceTupleShared5U64Bool.call_once,
      GlobalId.impl.index,show UScalar.cast .Usize id = index id from rfl,rem,shift,wrap,lift]
    apply Bool.eq_iff_iff.mpr
    simp [bits,eq]

structure Live (c : FileSymbolContext) (id : GlobalId) (g : Global) (v : Std.U64) : Prop where
  kept : swept c id = false
  symbol : c.resolution.globals.val[(index id).val]? = some g
  address : c.resolution.values.val[(index id).val]? = some v
  resolved : g.def ≠ .DeferredUndef

def wideFlag (wide : Bool) (v : Std.U64) (base : Std.U8) :=
  if wide ∧ 0x7f000000 ≤ v.val then 32#u8 else base

private theorem smallLimit : symbol_flags.SMALL_ADDRESS_LIMIT = ok 0x7f000000#u64 := by
  rw [symbol_flags.SMALL_ADDRESS_LIMIT,
    show 1#u64 <<< 31#i32 = ok 0x80000000#u64 by rfl,bind_ok,
    show 16#u64 <<< 20#i32 = ok 0x1000000#u64 by rfl,bind_ok]
  rfl

private theorem zero (x : Std.U8) : (0#u8 * x : Result Std.U8) = ok 0#u8 := by
  change UScalar.tryMk .U8 (0 * x.val) = _
  rw [Nat.zero_mul]
  rfl

private theorem one (x : Std.U8) : (1#u8 * x : Result Std.U8) = ok x := by
  rw [Straight.mul 1#u8 x (by scalar_tac)]
  apply congrArg
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change 1#8 * x.bv = x.bv
  simp

private theorem wrapZero (x : Std.U8) : Std.U8.wrapping_mul 0#u8 x = 0#u8 := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change 0#8 * x.bv = 0#8
  simp

private theorem wrapOne (x : Std.U8) : Std.U8.wrapping_mul 1#u8 x = x := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change 1#8 * x.bv = x.bv
  simp

variable {c : FileSymbolContext} {g : Global} {id : GlobalId} {v : Std.U64}
  {f i : Std.Usize} {obj : ObjectFile} {ty : Std.U8}

set_option linter.unusedSimpArgs false in
theorem assign (wide : Bool) (live : Live c id g v) (plain : ty ≠ 6#u8) (nz : v ≠ 0#u64) :
    global_slot wide false c (f,obj) i id (ty,false) = ok (v,wideFlag wide v 0#u8) := by
  obtain ⟨q,div,val⟩ := UScalar.div_spec (index id) (y := 64#usize) (by decide)
  have pos : v.val ≠ 0 := by scalar_tac
  have hit : c.resolution.globals.val[id.val]? = some g := by simpa [index] using live.symbol
  simp only [global_slot,GlobalId.impl.index,show UScalar.cast .Usize id = index id from rfl,
    bind_ok,div,alloc.vec.Vec.deref,core.slice.Slice.get,Slice.getElem?_Usize_eq,Slice.from_val,
    mask wide c id q val,live.kept,bald_elf_types.STT_TLS,get,live.address,
    Option.getD_some,SymbolValue.impl.resolved_value]
  cases wide <;> simp [plain,alloc.vec.Vec.index_usize,hit,value live.resolved,lift,
    core.convert.num.FromU8Bool.from,symbol_flags.MERGE,symbol_flags.WIDE_ADDRESS,
    symbol_flags.DISCARDED,symbol_flags.TLS,smallLimit,wideFlag,pos,zero,one,wrapZero,wrapOne]
  split <;> simp [zero,one,wrapZero,wrapOne]

set_option linter.unusedSimpArgs false in
theorem discarded (wide : Bool) (dead : swept c id = true) :
    global_slot wide false c (f,obj) i id (ty,false) = ok (0#u64,2#u8) := by
  obtain ⟨q,div,val⟩ := UScalar.div_spec (index id) (y := 64#usize) (by decide)
  simp only [global_slot,GlobalId.impl.index,show UScalar.cast .Usize id = index id from rfl,
    bind_ok,div,alloc.vec.Vec.deref,core.slice.Slice.get,Slice.getElem?_Usize_eq,Slice.from_val,
    mask wide c id q val,dead,ite_true,Bool.false_eq_true,ite_false]
  cases wide <;> simp [lift,core.convert.num.FromU8Bool.from,symbol_flags.MERGE,symbol_flags.WIDE_ADDRESS,
    symbol_flags.DISCARDED,symbol_flags.TLS,SymbolValue.impl.ZERO,SymbolValue.impl.resolved_value,
    smallLimit,zero,one,wrapZero,wrapOne]

#print axioms mask
#print axioms assign
#print axioms discarded
end DriverProductionApplyValue
