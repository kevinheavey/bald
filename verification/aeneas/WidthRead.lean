import Width
import OverflowMode

/-! The lazy scan consumes a one-byte length or flags word, a byte,
or a length-delimited blob. The remaining bytes can be arbitrary. -/
open Aeneas Aeneas.Std Result width
open OverflowMode
namespace Wasm.Width

abbrev Bytes := Slice Std.U8
abbrev Octets := List Std.U8

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

def Rest (r : Reader) (xs : Octets) : Prop :=
  r.pos.val ≤ r.bytes.val.length ∧ r.bytes.val.drop r.pos.val = xs

theorem beginRead (s : Bytes) : Rest ⟨s,0#usize⟩ s.val := by simp [Rest]

theorem plus (i n : Std.Usize) (bound : i.val + n.val ≤ Std.Usize.max) :
    ∃ j : Std.Usize, i + n = ok j ∧ j.val = i.val + n.val := by
  apply returned (UScalar.add_spec (x := i) (y := n) ?_)
  rwa [UScalar.max_USize_eq]

theorem small (r : Reader) (b : Std.U8) (xs : Octets) (head : Rest r (b::xs))
    (lo : b.val < 128) :
    ∃ (n : Std.U32) (s : Reader), r.u32 = ok (.Ok n,s) ∧ n.val = b.val ∧ Rest s xs := by
  obtain ⟨_,tail⟩ := head
  have present : r.bytes.val[r.pos.val]? = some b := by rw [← List.head?_drop,tail]; rfl
  have bound : r.pos.val < r.bytes.val.length := (List.getElem?_eq_some_iff.mp present).choose
  obtain ⟨j,next,eq⟩ := plus r.pos 1#usize (by
    have := Slice.length_ineq r.bytes
    simp
    omega)
  simp at eq
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) r.bytes r.pos =
      ok (some b) := by
    change ok r.bytes.val[r.pos.val]? = _
    rw [present]
  have lt : b < 128#u8 := lo
  refine ⟨core.convert.num.FromU32U8.from b,⟨r.bytes,j⟩,?_,?_,?_⟩
  · simp only [Reader.u32,get,bind_ok,ite_eq_left lt,addSize next,lift]
  · change (b.bv.setWidth 32).toNat = b.bv.toNat
    exact BitVec.toNat_setWidth_of_le (by decide)
  · exact ⟨show j.val ≤ r.bytes.val.length by omega, by
      change r.bytes.val.drop j.val = _
      rw [eq,← List.drop_drop,tail]; rfl⟩

theorem window (s : Bytes) (i n : Std.Usize) (fit : i.val + n.val ≤ s.val.length) :
    ∃ v, bald_binary_read.slice s i n = ok (some v) ∧
      v.val = (s.val.drop i.val).take n.val := by
  have mx := s.property
  have add := Std.Usize.checked_add_bv_spec i n
  cases h : Std.Usize.checked_add i n with
  | none => rw [h] at add; simp at add; omega
  | some j =>
    rw [h] at add
    have eq : j.val = i.val + n.val := add.2.1
    simp [bald_binary_read.slice, bald_binary_read.range_end, lift, h, core.option.Option.filter,
      bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
      core.option.Try.branch, core.option.FromResidual.from_residual, eq, fit,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index, List.slice]

theorem chunk (r : Reader) (n : Std.Usize) (row tail : Octets)
    (input : Rest r (row ++ tail)) (size : n.val = row.length) :
    ∃ (v : Bytes) (s : Reader), r.take n = ok (.Ok v,s) ∧ v.val = row ∧ Rest s tail := by
  obtain ⟨pos,rest⟩ := input
  have len := congrArg List.length rest
  rw [List.length_append,List.length_drop] at len
  have fit : r.pos.val + n.val ≤ r.bytes.val.length := by omega
  obtain ⟨v,cut,bytes⟩ := window r.bytes r.pos n fit
  obtain ⟨j,next,eq⟩ := plus r.pos n (fit.trans r.bytes.property)
  refine ⟨v,⟨r.bytes,j⟩,?_,?_,?_⟩
  · simp only [Reader.take,cut,bind_ok,core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,liftAddSize next]
  · simpa [rest,size] using bytes
  · exact ⟨show j.val ≤ r.bytes.val.length by omega,by
      change r.bytes.val.drop j.val = _
      rw [eq,← List.drop_drop,rest,size,List.drop_left]⟩

#print axioms small
#print axioms chunk

end Wasm.Width
