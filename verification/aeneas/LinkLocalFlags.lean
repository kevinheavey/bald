import LinkLocalCases
import LinkSlotStatic
import LinkSlotVisitor

/-! Preserve the flag byte written by the Rust visitor. A local
may carry a TLS, discard or wide-address bit, including on an unused
row. Neither the merge nor the deferred-lookup bit can be set. -/
open Aeneas Aeneas.Std Result
open Locals Locals.bald_input_types Locals.bald_layout_placement
open Locals.bald_elf_abi LinkReference.Slots
namespace LinkReference.LocalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def bits (discard tls wide : Bool) : Std.U8 :=
  (if discard then 2#u8 else 0#u8) ||| (if tls then 4#u8 else 0#u8) |||
    (if wide then 32#u8 else 0#u8)

private theorem direct (discard tls wide : Bool) : DirectFlag (bits discard tls wide) := by
  cases discard <;> cases tls <;> cases wide <;> unfold bits DirectFlag <;> decide

private theorem discardBit : (1#u8 * 2#u8 : Result Std.U8) = ok 2#u8 := by
  change UScalar.tryMk .U8 (1 * 2) = _
  rfl

private theorem tlsBit : (1#u8 * 4#u8 : Result Std.U8) = ok 4#u8 := by
  change UScalar.tryMk .U8 (1 * 4) = _
  rfl

theorem flags (wide undef : Bool) (ty : Std.U8) (target : Option Std.U32)
    (plain : ∀ p ∈ target, p ≠ MERGE_SEC) (v : SymbolValue) :
    eager.flags wide ty undef target v = ok (bits (target == some 0#u32)
      (ty == 6#u8 && !undef) (wide && decide (0x7f000000 ≤ v.val))) := by
  cases target
  case' some p =>
    have merge := plain p rfl
    simp only [eager.flags,PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,
      merge,decide_false,ite_self,DROPPED,PlacementTarget.impl.DROPPED,bind_ok]
    by_cases dropped : p = 0#u32
  case' none => unfold eager.flags
  all_goals
    cases wide <;> cases undef <;> by_cases tls : ty = 6#u8 <;>
      by_cases high : 0x7f000000 ≤ v.val <;>
      simp_all [lift,core.convert.num.FromU8Bool.from,bald_elf_types.STT_TLS,
        symbol_flags.MERGE,symbol_flags.DISCARDED,symbol_flags.TLS,symbol_flags.WIDE_ADDRESS,
        SymbolValue.impl.resolved_value,smallLimitLocal,bits,zeroMul,wideBit,discardBit,tlsBit] <;>
      simp [Nat.not_le_of_gt high,zeroMul]

variable {l : LocalLayout} {obj : ObjectFile} {file index : Std.Usize} {sym : Sym}

theorem visit (wide : Bool) (row : obj.symbols.val[index.val]? = some sym)
    (runs : Evaluated l file obj index) (init : SymbolValue) (byte : Std.U8) :
    ∃ info v flag, eager.visit wide l file obj index init byte = ok (info,v,flag) ∧
      Locals.value l file obj index = ok v ∧ DirectFlag flag := by
  obtain ⟨v,placed,drop,ev,plain⟩ := runs
  let target := placed.map fun x => x.2.out_sec
  have unmerged : ∀ p ∈ target, p ≠ MERGE_SEC := by
    intro p hit
    obtain ⟨⟨s,q⟩,atSec,rfl⟩ := Option.map_eq_some_iff.mp (show target = some p from hit)
    exact plain s q atSec
  have assigned := flags wide (decide (sym.st_shndx = SHN_UNDEF))
    (sym.st_info &&& 15#u8) target unmerged v
  refine ⟨(placed,drop),v,_,?_,?_,direct (target == some 0#u32)
    (sym.st_info &&& 15#u8 == 6#u8 && !decide (sym.st_shndx = SHN_UNDEF))
    (wide && decide (0x7f000000 ≤ v.val))⟩
  · cases placed with
    | none =>
      simp [eager.visit,ev,SymbolValue.impl.resolved,Slice.index_usize,row,
        Sym.impl.sym_type,Sym.impl.is_undef,core.option.Option.map,target] at assigned ⊢
      rw [assigned,bind_ok]
    | some pair =>
      obtain ⟨s,p⟩ := pair
      simp [eager.visit,ev,SymbolValue.impl.resolved,Slice.index_usize,row,
        Sym.impl.sym_type,Sym.impl.is_undef,core.option.Option.map,target,
        eager.visit.closure.Insts.CoreOpsFunctionFnOnceTuplePairSectionIdShared5PlacementPlacementTarget.call_once]
        at assigned ⊢
      rw [assigned,bind_ok]
  · simp only [Locals.value,ev,bind_ok]
    rfl

end LinkReference.LocalValue
