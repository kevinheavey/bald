import CommonPack
import IteratorStream
import LinkSelectionCommon

/-! A single iteration of the translated COMMON packer. It publishes
an offset only after the alignment and the size addition have succeeded. -/
open Aeneas Aeneas.Std Result ControlFlow alloc.vec
open LinkObjects LinkReference.Packing Relr.Dynamic.Place
namespace LinkReference.Storage
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Row := Std.U32 × Std.U64 × Std.U64
abbrev Offsets := Vec (Std.U32 × Std.U64)
abbrev Iter := core.slice.iter.Iter Row
abbrev next := @core.slice.iter.IteratorSliceIter.next Row

theorem last {i j : Iter} (stop : next i = ok (none,j)) (v : Offsets) (x a : Std.U64) :
    CommonPack.pack_checked_loop.body i v x a = ok (done (some (x,a),v)) := by
  unfold next at stop
  simp [CommonPack.pack_checked_loop.body,stop]

private theorem aligned (x a : Std.U64) (power : a.val ∣ maxAlignment) :
    ∃ r, CommonPack.bald_arithmetic.checked_align_up_pow2 x a = ok r ∧
      r.map UScalar.val = if roundTo a.val x.val < bound then some (roundTo a.val x.val) else none := by
  have h := Native.valid_align power
  obtain ⟨r,run,eq⟩ := LinkRepair.Extracted.returns (Extracted.alignChecked x a h)
  have align := Native.multiple (Nat.zero_le x.val) (valid_pos h) (dvd_zero a.val)
  simp only [Nat.sub_zero,Nat.zero_add] at align
  rw [align] at eq
  exact ⟨r,run,eq⟩

theorem step {i j : Iter} {g : Std.U32} {size a : Std.U64}
    (read : next i = ok (some (g,size,a),j)) (v : Offsets) (x m : Std.U64)
    (power : a.val ∣ maxAlignment) (room : v.val.length < Std.Usize.max) :
    let addr := roundTo a.val x.val
    if addr + size.val < bound then
      ∃ w y z, CommonPack.pack_checked_loop.body i v x m = ok (cont (j,w,y,z)) ∧
        w.val.map (fun p => (p.1,p.2.val)) = v.val.map (fun p => (p.1,p.2.val)) ++ [(g,addr)] ∧
        y.val = addr + size.val ∧ z.val = max m.val a.val
    else CommonPack.pack_checked_loop.body i v x m = ok (done (none,v)) := by
  obtain ⟨r,run,eq⟩ := aligned x a power
  unfold next at read
  simp [CommonPack.pack_checked_loop.body,read,run,lift]
  split at eq
  · obtain ⟨off,rfl,val⟩ := Option.map_eq_some_iff.mp eq
    have sum := Extracted.check off size
    rw [val] at sum
    split at sum
    · rename_i small
      obtain ⟨y,added,hy⟩ := Option.map_eq_some_iff.mp sum
      obtain ⟨w,pushed,data⟩ := LinkRepair.Extracted.returns (Vec.push_spec v (g,off) room)
      simp only [ite_eq_left small,bind_ok,added,pushed]
      refine ⟨w,y,_,rfl,by simp [data,val],hy,?_⟩
      unfold core.cmp.impls.OrdU64.max
      split <;> scalar_tac
    · rename_i full
      have no := Option.map_eq_none_iff.mp sum
      simp [ite_eq_right full,no]
  · rename_i full
    have no := Option.map_eq_none_iff.mp eq
    simp [ite_eq_right (show ¬ roundTo a.val x.val + size.val < bound by omega),
      no]

end LinkReference.Storage
