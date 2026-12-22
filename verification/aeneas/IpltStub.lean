import StubBytes
import ValidateStartup

/-! An IRELATIVE stub is `jmp *slot(%rip)`, padded with nops and
optionally preceded by `endbr64`. It is accepted exactly when its bytes
have that form and the unwrapped displacement reaches the slot. -/
open Aeneas Aeneas.Std Result bald_validate_startup
namespace IpltStub

set_option linter.unusedSimpArgs false

/-- The offset of the jump. -/
def start (ibt : Bool) : Nat := if ibt then 4 else 0

/-- Every byte except the displacement is fixed. -/
def Form (stub : List Std.U8) (ibt : Bool) : Prop :=
  (ibt = true → Stub.field stub 0 4 = [243#u8,15#u8,30#u8,250#u8]) ∧
    Stub.field stub (start ibt) 2 = [255#u8,37#u8] ∧
    Stub.field stub (start ibt + 6) (10 - start ibt) = List.replicate (10 - start ibt) 144#u8

/-- The slot that the jump reads, as an integer. -/
def target (stub : List Std.U8) (address : Nat) (ibt : Bool) : Int :=
  address + start ibt + 6 + Stub.signed (Stub.field stub (start ibt + 2) 4)

theorem jump (stub : Std.Array Std.U8 16#usize) (k e : Std.Usize) (h : e.val = k.val + 6)
    (le : k.val ≤ 10) :
    ∃ (j t two : Slice Std.U8) (a : Std.Array Std.U8 4#usize),
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) stub {start := k, «end» := e} = ok j ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) j
        {start := 2#usize} = ok t ∧
      core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 t = ok (.Ok a) ∧
      (core.num.I32.from_le_bytes a).val = Stub.signed (Stub.field stub.val (k.val + 2) 4) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) j
        {«end» := 2#usize} = ok two ∧
      two.val = Stub.field stub.val k.val 2 := by
  have len : stub.to_slice.val.length = 16 := by simp
  have same : stub.to_slice.val = stub.val := by simp
  obtain ⟨j,runJ,bytesJ⟩ := Stub.middle stub.to_slice k e (by omega) (by omega)
  have six : e.val - k.val = 6 := by omega
  rw [six,same] at bytesJ
  have lenJ : j.val.length = 6 := by
    rw [bytesJ,List.length_take,List.length_drop,← same]; omega
  obtain ⟨t,runT,bytesT⟩ := Stub.tail j 2#usize (by simp; omega)
  have bytesT' : t.val = j.val.drop 2 := bytesT
  obtain ⟨a,copy,bytesA⟩ := Stub.four t (by rw [bytesT',List.length_drop]; omega)
  obtain ⟨two,run2,bytes2⟩ := Stub.head j 2#usize (by simp; omega)
  have bytes2' : two.val = j.val.take 2 := bytes2
  refine ⟨j,t,two,a,runJ,runT,copy,?_,run2,?_⟩
  · rw [Stub.offset32,bytesA,bytesT',bytesJ,List.drop_take,List.drop_drop]
    rfl
  · rw [bytes2',bytesJ,List.take_take]
    rfl

theorem reached (address slot six : Std.U64) (d : Std.I32) :
    (do
      let o ← core.option.Option.and_then
        ifunc.stub_targets.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64
        (Std.U64.checked_add address six) d
      core.option.PartialEqOption.eq core.cmp.PartialEqU64 o (some slot)) =
    ok (decide (address.val + six.val ≤ Std.U64.max ∧
      ((address.val + six.val : Nat) : Int) + d.val = slot.val)) := by
  rcases Stub.add address six with ⟨over,big⟩|⟨next,over,value,fits⟩
  · simp [over,core.option.Option.and_then,core.option.PartialEqOption.eq,Nat.not_le.mpr big]
  have reach (z : Std.U64) := Stub.reaches next z (core.convert.num.FromI64I32.from d)
  rw [core.convert.num.FromI64I32.from_val_eq,value] at reach
  simp only [over,core.option.Option.and_then,
    ifunc.stub_targets.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,lift,bind_ok]
  cases found : Std.U64.checked_add_signed next (core.convert.num.FromI64I32.from d) with
  | none =>
    have no := (reach slot).not.mp (by rw [found]; simp)
    simp only [core.option.PartialEqOption.eq,no,and_false,decide_false]
  | some z =>
    have yes := (reach z).mp found
    simp only [core.option.PartialEqOption.eq,yes,fits,true_and]
    change ok (decide (z = slot)) = _
    congr 1
    rw [decide_eq_decide]
    constructor
    · rintro rfl; rfl
    · intro e; exact UScalar.eq_of_val_eq (by omega)

theorem widened (k : Std.Usize) (le : k.val ≤ 4) :
    ∃ i, (UScalar.cast .U64 k + 6#u64 : Result Std.U64) = ok i ∧
      Std.U64.wrapping_add (UScalar.cast .U64 k) 6#u64 = i ∧ i.val = k.val + 6 := by
  have v : (UScalar.cast .U64 k).val = k.val := by
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
    simp
    omega
  obtain ⟨i,run,wrap,sum⟩ := Straight.plus64 (UScalar.cast .U64 k) 6#u64 (by rw [v]; change k.val + 6 ≤ _; scalar_tac)
  exact ⟨i,run,wrap,by rw [sum,v]; rfl⟩

theorem rest_value (stub : Std.Array Std.U8 16#usize) (k : Std.Usize) (h : k.val ≤ 16) :
    ∃ rest, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) stub {start := k} = ok rest ∧
      rest.val = Stub.field stub.val k.val (16 - k.val) := by
  obtain ⟨rest,run,bytes⟩ := Stub.tail stub.to_slice k (by simpa using h)
  refine ⟨rest,run,?_⟩
  rw [bytes,Stub.field,List.take_of_length_le (by simp)]
  simp

open Classical in
theorem accepted (stub : Std.Array Std.U8 16#usize) (address slot : Std.U64) (ibt : Bool) :
    ifunc.stub_targets stub address slot ibt =
      ok (decide (Form stub.val ibt ∧ address.val + start ibt + 6 ≤ Std.U64.max ∧
        target stub.val address.val ibt = slot.val)) := by
  have endbr : ifunc.ENDBR64.val = [243#u8,15#u8,30#u8,250#u8] := by simp [ifunc.ENDBR64]
  unfold ifunc.stub_targets
  cases ibt
  · obtain ⟨rest,runR,bytesR⟩ := rest_value stub 6#usize (by simp)
    have bytesR' : rest.val = Stub.field stub.val 6 10 := bytesR
    obtain ⟨e,add,wrap,sum⟩ := Straight.plusSize 0#usize 6#usize (by simp; scalar_tac)
    obtain ⟨j,t,two,a,runJ,runT,copy,sign,run2,bytes2⟩ := jump stub 0#usize e (by simpa using sum) (by simp)
    obtain ⟨i,addI,wrapI,sumI⟩ := widened 0#usize (by simp)
    have bytes2' : two.val = Stub.field stub.val 0 2 := bytes2
    have sign' : (core.num.I32.from_le_bytes a).val = Stub.signed (Stub.field stub.val 2 4) := sign
    have sumI' : i.val = 6 := sumI
    simp only [Bool.false_eq_true,ite_false,runR,bind_ok,Stub.equal,bytesR',add,wrap,lift,runJ,runT,copy,
      core.result.Result.unwrap,addI,wrapI,run2,bytes2',reached,sumI',sign',Array.make_val,Array.repeat_val]
    have ten : List.replicate (10#usize : Std.Usize).val 144#u8 = List.replicate 10 144#u8 := rfl
    rw [ten]
    unfold Form target start
    have pad : List.replicate (10 - if false = true then 4 else 0) 144#u8 = List.replicate 10 144#u8 := rfl
    rw [pad]
    generalize List.replicate 10 144#u8 = nops
    by_cases pad : Stub.field stub.val 6 10 = nops <;>
    by_cases op : Stub.field stub.val 0 2 = [255#u8,37#u8] <;> simp [pad,op]
  · obtain ⟨first,runF,bytesF⟩ := Stub.head stub.to_slice 4#usize (by simp)
    have bytesF' : first.val = Stub.field stub.val 0 4 := by rw [bytesF]; simp [Stub.field]
    have runF' : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) stub {«end» := 4#usize} = ok first := runF
    obtain ⟨rest,runR,bytesR⟩ := rest_value stub 10#usize (by simp)
    have bytesR' : rest.val = Stub.field stub.val 10 6 := bytesR
    obtain ⟨e,add,wrap,sum⟩ := Straight.plusSize 4#usize 6#usize (by simp; scalar_tac)
    obtain ⟨j,t,two,a,runJ,runT,copy,sign,run2,bytes2⟩ := jump stub 4#usize e (by simpa using sum) (by simp)
    obtain ⟨i,addI,wrapI,sumI⟩ := widened 4#usize (by simp)
    have bytes2' : two.val = Stub.field stub.val 4 2 := bytes2
    have sign' : (core.num.I32.from_le_bytes a).val = Stub.signed (Stub.field stub.val 6 4) := sign
    have sumI' : i.val = 10 := sumI
    simp only [ite_true,runF',runR,bind_ok,Stub.equal,bytesF',endbr,bytesR',add,wrap,lift,runJ,runT,copy,
      core.result.Result.unwrap,addI,wrapI,run2,bytes2',reached,sumI',sign',Array.make_val,Array.repeat_val]
    have six : List.replicate (6#usize : Std.Usize).val 144#u8 = List.replicate 6 144#u8 := rfl
    rw [six]
    unfold Form target start
    have pad : List.replicate (10 - if true = true then 4 else 0) 144#u8 = List.replicate 6 144#u8 := rfl
    rw [pad]
    generalize List.replicate 6 144#u8 = nops'
    by_cases mark : Stub.field stub.val 0 4 = [243#u8,15#u8,30#u8,250#u8] <;>
    by_cases pad : Stub.field stub.val 10 6 = nops' <;>
    by_cases op : Stub.field stub.val 4 2 = [255#u8,37#u8] <;> simp [mark,pad,op,Nat.add_assoc,add_assoc]

#print axioms accepted
end IpltStub
