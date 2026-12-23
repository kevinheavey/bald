import OrFields
import MachoLinkTables

/-! Bytes that Bald appends, as the little-endian fields of the reference. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le)
namespace MachoOctets

def octet (b : Std.U8) : UInt8 := ⟨b.bv⟩

/-- A buffer's bytes in the type that the reference uses. -/
abbrev octets (l : List Std.U8) : List UInt8 := l.map octet

theorem little : ∀ (n : Nat) {w : Nat} (b : BitVec w), w = 8 * n →
    b.toLEBytes.map (fun c => (⟨c⟩ : UInt8)) = le n b.toNat
  | 0, w, b, h => by subst h; simp [BitVec.toLEBytes,le]
  | n+1, w, b, h => by
    rw [BitVec.toLEBytes,ite_eq_left (by omega),List.map_cons,little n _ (by omega),le]
    have fit : (b >>> 8).toNat < 2 ^ (w - 8) := by
      rw [OrFields.high,Nat.div_lt_iff_lt_mul (by decide),← Nat.pow_add,Nat.sub_add_cancel (by omega)]
      exact b.isLt
    congr 1
    · apply UInt8.toNat_inj.mp
      change (b.setWidth 8).toNat = _
      rw [MachoLink.Tables.byte_toNat (Nat.mod_lt _ (by decide)),BitVec.toNat_setWidth]
    · rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt fit,OrFields.high]; rfl

private theorem push (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (room : v.val.length + s.val.length ≤ Std.Usize.max) :
    ∃ r, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok r ∧ r.val = v.val ++ s.val :=
  Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) room)

theorem push32 (v : alloc.vec.Vec Std.U8) (x : Std.U32) (room : v.val.length + 4 ≤ Std.Usize.max) :
    ∃ r, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (Array.to_slice (core.num.U32.to_le_bytes x)) = ok r ∧
      octets r.val = octets v.val ++ le 4 x.val ∧ r.val.length = v.val.length + 4 := by
  have is : (Array.to_slice (core.num.U32.to_le_bytes x)).val = x.bv.toLEBytes.map (@UScalar.mk .U8) := by
    simp [Array.to_slice,core.num.U32.to_le_bytes]
  obtain ⟨r,run,e⟩ := push v (Array.to_slice (core.num.U32.to_le_bytes x)) (by rw [is]; simpa using room)
  refine ⟨r,run,?_,by rw [e,is]; simp⟩
  rw [e,octets,List.map_append,is,List.map_map]
  exact congrArg _ (little 4 x.bv rfl)

theorem push64 (v : alloc.vec.Vec Std.U8) (x : Std.U64) (room : v.val.length + 8 ≤ Std.Usize.max) :
    ∃ r, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (Array.to_slice (core.num.U64.to_le_bytes x)) = ok r ∧
      octets r.val = octets v.val ++ le 8 x.val ∧ r.val.length = v.val.length + 8 := by
  have is : (Array.to_slice (core.num.U64.to_le_bytes x)).val = x.bv.toLEBytes.map (@UScalar.mk .U8) := by
    simp [Array.to_slice,core.num.U64.to_le_bytes]
  obtain ⟨r,run,e⟩ := push v (Array.to_slice (core.num.U64.to_le_bytes x)) (by rw [is]; simpa using room)
  refine ⟨r,run,?_,by rw [e,is]; simp⟩
  rw [e,octets,List.map_append,is,List.map_map]
  exact congrArg _ (little 8 x.bv rfl)

theorem push16 (v : alloc.vec.Vec Std.U8) (x : Std.U16) (room : v.val.length + 2 ≤ Std.Usize.max) :
    ∃ r, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (Array.to_slice (core.num.U16.to_le_bytes x)) = ok r ∧
      octets r.val = octets v.val ++ le 2 x.val ∧ r.val.length = v.val.length + 2 := by
  have is : (Array.to_slice (core.num.U16.to_le_bytes x)).val = x.bv.toLEBytes.map (@UScalar.mk .U8) := by
    simp [Array.to_slice,core.num.U16.to_le_bytes]
  obtain ⟨r,run,e⟩ := push v (Array.to_slice (core.num.U16.to_le_bytes x)) (by rw [is]; simpa using room)
  refine ⟨r,run,?_,by rw [e,is]; simp⟩
  rw [e,octets,List.map_append,is,List.map_map]
  exact congrArg _ (little 2 x.bv rfl)

/-- A step of a run that succeeds. -/
theorem step {α β} {x : Result α} {f : α → Result β} {v : β} (run : (x >>= f) = ok v) : ∃ y, x = ok y ∧ f y = ok v := by
  cases x with
  | ret y => exact ⟨y,rfl,by simpa using run⟩
  | vis e k => simp at run
  | div => simp at run

theorem next_some {α} {s : Slice α} {n x r} (h : s.val.drop n = x :: r) :
    core.slice.iter.IteratorSliceIter.next (⟨s,n⟩ : core.slice.iter.Iter α) = ok (some x,⟨s,n+1⟩) ∧ s.val.drop (n+1) = r := by
  have less : n < s.val.length := by
    have := congrArg List.length h
    simp at this; omega
  rw [List.drop_eq_getElem_cons less,List.cons.injEq] at h
  refine ⟨?_,h.2⟩
  simp [core.slice.iter.IteratorSliceIter.next,less]; exact h.1

theorem next_none {α} {s : Slice α} {n} (h : s.val.drop n = []) :
    core.slice.iter.IteratorSliceIter.next (⟨s,n⟩ : core.slice.iter.Iter α) = ok (none,⟨s,n⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next,Nat.not_lt.mpr (List.drop_eq_nil_iff.mp h)]

end MachoOctets
