import OverflowMode
import WasmFive
import WasmLength
import WasmNameRange

/-! The padded writer preserves any previous output, the section ID and
the complete payload after the optional data count. The emitted sizes
and counts are themselves checked by the length decoder specification. -/
open Aeneas Aeneas.Std Result names alloc.vec
open OverflowMode
namespace Wasm.Room

abbrev Out := Vec Std.U8

private theorem append (out : Out) (n : Std.U32) (space : out.val.length + 5 ≤ Std.Usize.max) :
    Vec.extend (core.iter.traits.collect.IntoIteratorArray Std.U8 5#usize) out (field n)
      ⦃ v => v.val = out.val ++ bytes5 n ⦄ := by
  have cap : (out.val ++ (field n).val).length ≤ Std.Usize.max := by simpa using space
  rw [Vec.extend_array _ _ cap]
  simp
  rfl

private theorem copy (out : Out) (s : Bytes) (space : out.val.length + s.val.length ≤ Std.Usize.max) :
    Vec.extend_from_slice core.clone.CloneU8 out s ⦃ v => v.val = out.val ++ s.val ⦄ :=
  Vec.extend_from_slice_spec _ _ _ (by intros; rfl) space

private theorem segment (image : Bytes) (a b : Std.Usize)
    (lo : a.val ≤ b.val) (hi : b.val ≤ image.val.length) :
    ∃ t, window image a b = ok (some t) ∧ t.val = image.val.slice a.val b.val ∧
      t.val.length = b.val - a.val := by
  rcases bounds image a b with ⟨_,miss⟩ | ⟨t,get,_,_,part⟩
  · exact (miss ⟨lo,hi⟩).elim
  · exact ⟨t,get,part,by rw [part,List.slice_length]; omega⟩

def Written (out : Out) (id : Std.U8) (body : List Std.U8) (r : Option Unit × Out) : Prop :=
  r.1 = some () ∧ ∃ n : Std.U32, n.val = body.length ∧
    r.2.val = out.val ++ id :: (bytes5 n ++ body) ∧
    digits 10 (bytes5 n ++ body) = (5,some body.length)

theorem paddedCode (out : Out) (image : Bytes) (s : Section)
    (lo : s.payload.val ≤ s.end.val) (hi : s.end.val ≤ image.val.length)
    (word : s.end.val - s.payload.val ≤ Std.U32.max)
    (space : out.val.length + 6 + (s.end.val - s.payload.val) ≤ Std.Usize.max) :
    push_padded false out image s ⦃ r =>
      Written out s.id (image.val.slice s.payload.val s.end.val) r ⦄ := by
  obtain ⟨t,get,part,len⟩ := segment image s.payload s.end lo hi
  unfold window at get
  simp only [push_padded,Bool.false_eq_true,ite_false,get,bind_ok,core.option.Try.branch]
  obtain ⟨size,runSize,h⟩ := returned (UScalar.add_spec (x := t.len) (y := 0#usize) (by scalar_tac))
  simp only [liftAddSize runSize,bind_ok]
  have sizeEq : size.val = t.val.length := by simpa [Slice.len] using h
  apply WP.spec_bind (Vec.push_spec out s.id (by omega))
  intro v hv
  have lv := congrArg List.length hv
  simp only [List.length_append,List.length_singleton] at lv
  apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec size)
  rintro r ⟨good,_⟩
  obtain ⟨n,nr,hn⟩ := good (by omega)
  simp only [nr,core.result.Result.ok,bind_ok,encoded]
  apply WP.spec_bind (append v n (by omega))
  intro w hw
  apply WP.spec_bind (copy w t (by simp [hw,bytes5]; omega))
  intro z hz
  simp only [WP.spec_ok,Written,← part]
  refine ⟨trivial,n,hn.trans sizeEq,?_,?_⟩
  · simp [hz,hw,hv]
  · rw [paddedDigits,hn,sizeEq]

private theorem countField (image : Bytes) (i : Std.Usize) (used n : Nat)
    (read : digits 10 (image.val.drop i.val) = (used,some n)) (fit32 : n ≤ Std.U32.max) :
    ∃ (j : Std.Usize) (x : Std.U64), uleb image i = ok (some x,j) ∧
      x.val = n ∧ j.val = i.val + used := by
  obtain ⟨⟨x,j⟩,he,hx,hj⟩ := returned (lengthField image i)
  have fit64 : n < 2^64 := by scalar_tac
  rw [read] at hx hj
  simp only [fit,Option.filter_some,decide_eq_true fit64,ite_true] at hx
  rcases x with _|x
  · contradiction
  · exact ⟨j,x,he,Option.some.inj hx,hj⟩

theorem paddedData (out : Out) (image : Bytes) (s : Section) (used count : Nat)
    (read : digits 10 (image.val.drop s.payload.val) = (used,some count))
    (count32 : count ≤ Std.U32.max)
    (lo : s.payload.val + used ≤ s.end.val) (hi : s.end.val ≤ image.val.length)
    (word : s.end.val - (s.payload.val + used) + 5 ≤ Std.U32.max)
    (space : out.val.length + 11 + (s.end.val - (s.payload.val + used)) ≤ Std.Usize.max) :
    push_padded true out image s ⦃ r =>
      ∃ c : Std.U32, c.val = count ∧
        let rest := image.val.slice (s.payload.val + used) s.end.val
        Written out s.id (bytes5 c ++ rest) r ∧
        digits 10 (bytes5 c ++ rest) = (5,some count) ⦄ := by
  obtain ⟨j,x,run,hx,hj⟩ := countField image s.payload used count read count32
  obtain ⟨t,get,part,len⟩ := segment image j s.end (by omega) hi
  rw [hj] at len part
  rw [← len] at space word
  unfold window at get
  simp only [push_padded,ite_true,run,uncurry,core.option.Try.branch,bind_ok]
  apply WP.spec_bind (core.convert.num.TryFromU32U64.try_from.step_spec x)
  rintro r ⟨good,_⟩
  obtain ⟨c,cr,hc⟩ := good (by omega)
  simp only [cr,core.result.Result.ok,get,bind_ok]
  have add : t.len.val + (5#usize).val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    simp [Slice.len]
    omega
  obtain ⟨size,runSize,h⟩ := returned (UScalar.add_spec (x := t.len) (y := 5#usize) add)
  simp only [liftAddSize runSize,bind_ok]
  have sizeEq : size.val = t.val.length + 5 := by simpa [Slice.len] using h
  apply WP.spec_bind (Vec.push_spec out s.id (by omega))
  intro v hv
  have lv := congrArg List.length hv
  simp only [List.length_append,List.length_singleton] at lv
  apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec size)
  rintro r ⟨good,_⟩
  obtain ⟨n,nr,hn⟩ := good (by omega)
  simp only [nr,bind_ok,encoded]
  apply WP.spec_bind (append v n (by omega))
  intro w hw
  apply WP.spec_bind (append w c (by simp [hw,bytes5]; omega))
  intro y hy
  apply WP.spec_bind (copy y t (by simp [hy,hw,bytes5]; omega))
  intro z hz
  simp only [WP.spec_ok,← part]
  refine ⟨c,hc.trans hx,?_,by rw [paddedDigits,hc,hx]⟩
  have eq : n.val = (bytes5 c ++ t.val).length := by rw [hn,sizeEq]; simp [bytes5]
  refine ⟨rfl,n,eq,?_,?_⟩
  · simp [hz,hy,hw,hv]
  · rw [paddedDigits,eq]

#print axioms paddedCode
#print axioms paddedData
end Wasm.Room
