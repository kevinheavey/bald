import RelrResidual

/-! Symbol indices and the machine-specific TLS relocation payloads. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode Reader
namespace Changes

def missing := "a dynamic relocation names an export that goes"

private theorem message :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "a dynamic relocation names an export that goes") = ok missing := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some missing := by rw [← he]; decide +kernel
  rw [h]

def symbol (index : Slice Std.U32) (s : Std.U32) : core.result.Result Std.U32 String :=
  match index.val[s.val]? with
  | none => .Err missing
  | some v => if v = 4294967295#u32 then .Err missing else .Ok v

theorem symbolEq (index : Slice Std.U32) (s : Std.U32) :
    renumbered index s = ok (symbol index s) := by
  simp [renumbered, symbol, core.slice.Slice.get, core.option.Option.copied,
    lift, core.convert.IntoFrom.into, message]
  split <;> simp [*]
  split <;> simp_all
  · rfl
  · assumption

abbrev Payload := List Rela × Option (Std.U64 × Std.U64)

def layout : Machine → Std.U32 × Std.U32 × Option Std.U64
  | .X86_64 => (16#u32, 18#u32, some 0#u64)
  | .Aarch64 => (1031#u32, 1030#u32, none)
  | .Riscv64 => (7#u32, 11#u32, some 2048#u64)

def payload (m : Machine) (o : Own) : Payload :=
  let (modKind, offKind, bias) := layout m
  let row (k : Std.U32) (v : Std.U64) : Rela := ⟨o.slot, 0#u32, k, ⟨v.bv⟩⟩
  let make (fresh : Bool) (v : Std.U64) : Payload :=
    match o.kind, bias with
    | .Offset, _ => ([row offKind v], none)
    | .Pair, none => ([row modKind v], none)
    | .Pair, some b =>
      (if fresh then [row modKind 0#u64] else [],
       some (o.slot.wrapping_add 8#u64, v.wrapping_sub b))
  match o.change with
  | .Removed => ([], none)
  | .Created v => make true v
  | .Existing v => make false v

def generate (m : Machine) (o : Own) : Result Payload := do
  let p ← refill m o
  ok (p.1.val, p.2)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
theorem payloadEq (m : Machine) (o : Own) (room : o.slot.val + 8 < 2^64) :
    generate m o = ok (payload m o) := by
  obtain ⟨s, k, c⟩ := o
  have add := (add64 s 8#u64 (by simpa using room)).1
  cases m <;> cases k <;> cases c <;>
    simp [lift, core.num.U64.wrapping_sub, alloc.slice.Slice.into_vec, generate, refill, told, Own.created, layout, payload, add,
      refill.closure.Insts.CoreOpsFunctionFnPairU32U64VecRela.call,
      R_X86_64_DTPMOD64, R_X86_64_TPOFF64, R_AARCH64_TLSDESC,
      R_AARCH64_TLS_TPREL64, R_RISCV_TLS_DTPMOD64, R_RISCV_TLS_TPREL64] <;> first | rfl | exact ⟨rfl, rfl⟩

end Changes
#print axioms Changes.symbolEq
#print axioms Changes.payloadEq
end Relr.Extracted
