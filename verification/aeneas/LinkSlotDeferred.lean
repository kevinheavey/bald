import LinkSlotRefines

/-! The flag of a name without a definition whose uses TLS relaxation should have removed
(`__tls_get_addr`). The applier refuses a use that is left (`ApplyDeferred`). -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types Slots.bald_resolve_types
namespace LinkReference.Slots
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000

variable {c : FileSymbolContext} {g : Global} {id : GlobalId} {f i : Std.Usize} {obj : ObjectFile}

private theorem times (b : Bool) (x : Std.U8) :
    (core.convert.num.FromU8Bool.from b * x : Result Std.U8) = ok (if b then x else 0#u8) := by
  cases b
  · exact zeroMul x
  · change UScalar.tryMk .U8 (1 * x.val) = _
    rw [Nat.one_mul]
    have small : x.val < 256 := by scalar_tac
    simp [UScalar.tryMk,UScalar.tryMkOpt,UScalar.check_bounds,UScalar.ofNatCore,small]
    rfl

/-- Every use of such a name that is not swept gets the flag, whatever its type is. Assignment
leaves the value of the name at zero. -/
theorem deferred (wide merge : Bool) (ty : Std.U8) (kept : swept c id = false)
    (symbol : c.resolution.globals.val[(index id).val]? = some g)
    (address : c.resolution.values.val[(index id).val]?.getD 0#u64 = 0#u64)
    (absent : g.def = .DeferredUndef) :
    ∃ flags, global_slot wide false c (f,obj) i id (ty,merge) = ok (0#u64,flags) ∧
      flags &&& symbol_flags.DEFERRED ≠ 0#u8 := by
  obtain ⟨q,div,val⟩ := UScalar.div_spec (index id) (y := 64#usize) (by decide)
  have hit : c.resolution.globals.val[id.val]? = some g := by simpa [index] using symbol
  have none_ : Global.impl.value g 0#u64 = ok none := by
    simp [Global.impl.value,absent,core.bool.Bool.then]
  have small : symbol_flags.SMALL_ADDRESS_LIMIT = ok 0x7f000000#u64 := smallLimit
  simp only [global_slot,GlobalId.impl.index,show UScalar.cast .Usize id = index id from rfl,
    bind_ok,div,alloc.vec.Vec.deref,core.slice.Slice.get,Slice.getElem?_Usize_eq,Slice.from_val,
    mask wide c id q val,kept,get,address,SymbolValue.impl.resolved_value]
  have flag (b : Bool) (x : Std.U8) := flagProducts (times b x)
  by_cases tls : ty = 6#u8 <;> cases wide <;> cases merge <;>
    simp [tls,bald_elf_types.STT_TLS,alloc.vec.Vec.index_usize,hit,absent,none_,small,lift,flag,
      symbol_flags.MERGE,symbol_flags.WIDE_ADDRESS,symbol_flags.DISCARDED,symbol_flags.TLS,
      symbol_flags.UNBOUND_IMPORT,symbol_flags.DEFERRED]

#print axioms deferred
end LinkReference.Slots
