import PltRecord

/-! The theorems of [PltRecord](PltRecord.lean) for the `.plt` of a small program with IBT: 64 bytes at 0x401020. Its record has a header of its own, is 100 bytes into the
`.eh_frame` at 0x402000, and this section is at 0x2000 in the file. -/
open Aeneas Aeneas.Std Result
open bald_plt_unwind bald_plt_unwind_types
namespace PltRecordExample

def entries : x86.Entries := { split := true, header := true, ibt := true, bias := false }
def blank : Plan := .mk none 100#u64 0#u32 64#u64 0#u64 (Array.repeat 128#usize 0#u8) 0#u8 false true false 100#u64 0#u8 16#u8 0#u8 none

open LinkReference.Frames LinkReference.Dynamic.Compare.Unwind in
theorem instructions : Cfa.decode ((PltRecord.ops entries ++ List.replicate (PltRecord.rounded false (PltRecord.rulesAt true false+(PltRecord.ops entries).length)-
    (PltRecord.rulesAt true false+(PltRecord.ops entries).length)) 0#u8).map (·.val)) = Cfa.program (pltRulesFor true) := by
  have := PltRecord.decoded true false entries (.inr rfl)
  exact this

/-- `describe` makes the record, and `place` puts it at 0x2064 in the file, with a row for the search table that leads from the PLT to its description. -/
theorem written : ∃ (a : Std.Array Std.U8 128#usize) (len start mask : Std.U8) (r : x86.Placed), let p : Plan := .mk none 100#u64 0#u32 64#u64 0#u64 a len false true false 100#u64 start 16#u8 mask none
    x86.describe blank none entries = ok (.Ok (),p) ∧ len.val = 60 ∧ start.val = 24 ∧ x86.place p 0#u64 0x2000#u64 0x402000#u64 0x401020#u64 = ok (.Ok r) ∧ r.at.val = 0x2064 ∧
      r.row.1.val = 0x401020 ∧ r.row.2.val = 0x40207c := by
  obtain ⟨a,len,start,mask,_,_,run,start_,len_,_⟩ := PltRecord.described blank none entries rfl rfl (by simp [blank,Array.repeat]) (by decide) (by simp)
  have start_ : start.val = 24 := start_
  have len_ : len.val = 60 := len_
  have top := Std.Usize.max_def
  have code : (core.num.U64.wrapping_add 0x401020#u64 0#u64).val = 0x401020 := by decide
  obtain ⟨r,_,_,put,at_,_,_,_,row,row'⟩ := PltRecord.placed (.mk none 100#u64 0#u32 64#u64 0#u64 a len false true false 100#u64 start 16#u8 mask none) 0#u64 0x2000#u64 0x402000#u64 0x401020#u64
    rfl rfl rfl rfl (by show start.val+16 ≤ len.val; omega) (by show len.val ≤ 128; omega) (by show 64 < 2^31; decide) (by show 0x2000+0+100 ≤ _; scalar_tac) (by show 0x402000+0+100+start.val+8 < _; omega)
    (by
      show -2^31 ≤ ((core.num.U64.wrapping_add 0x401020#u64 0#u64).val : Int)-(0x402000+0+100+start.val+8 : Nat) ∧
        ((core.num.U64.wrapping_add 0x401020#u64 0#u64).val : Int)-(0x402000+0+100+start.val+8 : Nat) < 2^31
      rw [code,start_]; decide)
  have row' : r.row.2.val = 0x402000+0+100+start.val := row'
  exact ⟨a,len,start,mask,r,run,len_,start_,put,at_,by rw [row]; exact code,by rw [row',start_]⟩

def plan : Plan := .mk none 100#u64 0#u32 64#u64 0#u64 (Array.repeat 128#usize 0#u8) 60#u8 false true false 100#u64 24#u8 16#u8 0#u8 none

-- Only one overflow mode has the wrapped sum.
set_option linter.unusedSimpArgs false in
/-- Bald needs no other layout for this record, since the distance and the size fit in 32 bits. -/
theorem fits : ∃ h, Plan.hints plan 0x402000#u64 0x401020#u64 = ok h ∧ h.wide = false ∧ plan.span.val < 2^31 := by
  obtain ⟨at_,add,wrap,is⟩ := Straight.plusSize (core.convert.num.FromUsizeU8.from 24#u8) 8#usize (by simp; scalar_tac)
  have at_is : (UScalar.cast .U64 at_ : Std.U64) = 32#u64 := by
    apply UScalar.eq_of_val_eq
    have twenty : (core.convert.num.FromUsizeU8.from 24#u8).val = 24 := by simp
    rw [UScalar.cast_val_eq,is,twenty]; rfl
  have near : -2^31 ≤ (UScalar.hcast .I64 (core.num.U64.wrapping_sub (core.num.U64.wrapping_add 0x401020#u64 0#u64)
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add 0x402000#u64 100#u64) 32#u64)) : Std.I64).val ∧ (UScalar.hcast .I64 (core.num.U64.wrapping_sub (core.num.U64.wrapping_add 0x401020#u64 0#u64)
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add 0x402000#u64 100#u64) 32#u64)) : Std.I64).val < 2^31 := by decide
  have run : ∃ h, Plan.hints plan 0x402000#u64 0x401020#u64 = ok h ∧ h.wide = false := by
    unfold Plan.hints Plan.pc_offset
    simp only [plan,Plan.fde,Plan.offset,Plan.code_offset,Plan.wide,Plan.x64,Plan.span,Plan.bias,Plan.phase,Plan.mask,lift,bind_ok,add,wrap,at_is,core.convert.num.TryFromI32I64.try_from,near,
      and_self,_root_.dite_true,core.result.Result.is_err,Bool.false_eq_true,ite_false,ite_true,core.option.Option.is_some,Option.isSome_none]
    exact ⟨⟨false,false⟩,rfl,rfl⟩
  obtain ⟨h,run,same⟩ := run
  exact ⟨h,run,same,(PltRecord.settled plan _ _ rfl rfl h run same (by decide) (by decide)).1⟩

#print axioms instructions
#print axioms written
#print axioms fits
end PltRecordExample
