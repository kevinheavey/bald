import LayoutBuildOptions
import Straight

/-! `DT_FLAGS` and `DT_FLAGS_1`: the requested bits, and those that the driver and the TLS model add or drop. -/
open Aeneas Aeneas.Std Result bald_layout_build_options
namespace DynamicFlags
set_option linter.unusedSimpArgs false
open bald_layout_dyn_init bald_got_types bald_got_key bald_elf_types

/-- A slot with an offset from the thread pointer, which only the static TLS model can fill. -/
def threadOffset : GotEntry → Bool
  | .TpOff _ | .TpOffAt _ _ | .NegTpOff _ => true
  | _ => false

theorem has_thread_offset_exact (got : GotTable) :
    has_thread_offset got = ok (got.entries.val.any fun e => threadOffset e.1) := by
  have eq := core.slice.iter.IteratorSliceIter.any_eq
    has_thread_offset.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64Bool () (fun e => threadOffset e.1)
    (by rintro ⟨e,_⟩; cases e <;> rfl) got.entries.deref 0
  unfold has_thread_offset
  simp only [core.slice.Slice.iter,bind_ok,bind_tc_ok]
  rw [eq]
  simp [alloc.vec.Vec.deref]

/-- The table says without a scan that it has only address slots. -/
def addressesOnly (got : GotTable) : Bool :=
  got.no_relaxable_addresses && got.offsets.entries.isEmpty &&
    match got.global_addr with
    | some (.Global _) | some (.Local _) => true
    | _ => false

theorem only_indexed_exact (got : GotTable) : GotTable.only_indexed_addresses got = ok (addressesOnly got) := by
  unfold GotTable.only_indexed_addresses addressesOnly
  cases got.no_relaxable_addresses <;> cases got.global_addr with
  | none => simp [core.option.Option.as_deref]
  | some a => cases a <;> simp [core.option.Option.as_deref,core.ops.deref.DerefBoxInst,alloc.boxed.Box.deref,std.collections.hash.map.HashMap.is_empty]

/-- The outputs whose static TLS slots the driver reports. -/
def reports (arch : Arch) (shared pie lld : Bool) : Bool :=
  match arch with
  | .Aarch64 | .Aarch64Be => shared && lld
  | .Sh4 | .Sh4Be | .LoongArch64 | .LoongArch32 => shared || pie && !lld
  | _ => shared

def isArm : Arch → Bool
  | .Aarch64 | .Aarch64Be => true
  | _ => false

/-- Targets whose GNU position-independent executables report static TLS too. -/
def gnuPic : Arch → Bool
  | .Sh4 | .Sh4Be | .LoongArch64 | .LoongArch32 => true
  | _ => false

def staticTls (got : GotTable) (arch : Arch) (shared pie lld : Bool) : Bool :=
  reports arch shared pie lld && !addressesOnly got && got.entries.val.any fun e => threadOffset e.1

def bit (on : Bool) (x : Std.U64) : Std.U64 := if on then x else 0#u64

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Requested flags stay. `DF_SYMBOLIC`, `DF_BIND_NOW` and `DF_STATIC_TLS` are 2, 8 and 16. `DF_1_NOW` and `DF_1_PIE` are 1
and 0x8000000. An executable from GNU ld or mold drops `DF_1_NODELETE`, `DF_1_INITFIRST` and `DF_1_NOOPEN`, which are 0x68. -/
theorem flags_exact (got : GotTable) (shared pie lld : Bool) (arch : Arch) (now symbolic : Bool) (old modern : Std.U64) :
    configure_dynamic_flags got (shared,pie,lld,arch) now symbolic old modern =
      ok (bit now 8#u64 ||| bit symbolic 2#u64 ||| bit (staticTls got arch shared pie lld) 16#u64 ||| old,
        bit (pie && !shared) 0x8000000#u64 ||| bit now 1#u64 |||
          (if shared || lld then modern else modern &&& ~~~0x68#u64)) := by
  unfold configure_dynamic_flags staticTls
  simp only [only_indexed_exact,has_thread_offset_exact,uncurry,bind_ok,bind_tc_ok]
  generalize addressesOnly got = indexed
  generalize (got.entries.val.any fun e => threadOffset e.1) = slots
  have arm : Arch.is_aarch64 arch = ok (isArm arch) := by cases arch <;> rfl
  have policy : reports arch shared pie lld = if isArm arch then shared && lld else shared || (gnuPic arch && pie && !lld) := by
    cases arch <;> cases shared <;> cases pie <;> cases lld <;> rfl
  rw [policy]
  have pieBit (b : Bool) : core.convert.num.FromU64Bool.from b * DF_1_PIE = ok (bit b 0x8000000#u64) := by
    rw [DF_1_PIE]; cases b <;> rfl
  have pieWrap (b : Bool) : U64.wrapping_mul (core.convert.num.FromU64Bool.from b) DF_1_PIE = bit b 0x8000000#u64 := by
    rw [DF_1_PIE]; cases b <;> rfl
  have nowBit (b : Bool) : core.convert.num.FromU64Bool.from b * DF_1_NOW = ok (bit b 1#u64) := by
    rw [DF_1_NOW]; cases b <;> rfl
  have nowWrap (b : Bool) : U64.wrapping_mul (core.convert.num.FromU64Bool.from b) DF_1_NOW = bit b 1#u64 := by
    rw [DF_1_NOW]; cases b <;> rfl
  have dropped : ~~~(DF_1_INITFIRST ||| DF_1_NODELETE ||| DF_1_NOOPEN) = ~~~0x68#u64 := by
    rw [DF_1_INITFIRST,DF_1_NODELETE,DF_1_NOOPEN]; rfl
  have pick {α : Type} (c : Bool) (a b : α) :
      (if c = true then ok a else ok b) = ok (if c = true then a else b) := by cases c <;> rfl
  rw [DF_BIND_NOW,DF_SYMBOLIC,DF_STATIC_TLS]
  cases lld <;> cases shared <;> cases pie <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,arm,bind_ok,bind_tc_ok,uncurry,lift,pieBit,pieWrap,nowBit,nowWrap,dropped,
      pick] <;>
    first
    | cases now <;> cases symbolic <;> cases indexed <;> cases slots <;> cases isArm arch <;> cases gnuPic arch <;> rfl
    | cases arch <;> simp only [Bool.false_eq_true,ite_false,ite_true,pick,bind_ok,bind_tc_ok,uncurry,arm] <;>
        cases now <;> cases symbolic <;> cases indexed <;> cases slots <;> rfl
    -- Runs only when the proof breaks. Lean stops at a hundred errors, before it prints the axioms.
    | fail "the flags differ"

#print axioms flags_exact
end DynamicFlags
