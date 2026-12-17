import RelrFile
import RelrEncode

/-! The edit queue stores signed addends as raw bits, followed on success
by two tag values and the (possibly empty) encoded table. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Edit
open decode alloc.vec

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

abbrev Queue := List (Nat × List Nat)
abbrev bytes (v : Vec Std.U8) := v.val.map UScalar.val
def queue (w : Writes) : Queue := w.bytes.val.map fun (p, v) => (p.val, bytes v)

@[simp] theorem queueLength (w : Writes) : (queue w).length = w.bytes.val.length := by
  simp [queue]

def put (p : Nat) (data : List Nat) : Queue :=
  if data = [] then [] else [(p, data)]

theorem enqueue (w : Writes) (p : Std.U64) (v : Vec Std.U8)
    (room : w.bytes.val.length < Std.Usize.max) :
    w.put p v ⦃ out => queue out = queue w ++ put p.val (bytes v) ⦄ := by
  simp only [Writes.put, Vec.is_empty, bind_ok]
  split
  · rename_i h
    simp [put, show v.val = [] by simpa [Vec.length] using h]
  · rename_i h
    apply WP.spec_bind (Vec.push_spec _ _ room)
    intro r eq
    simp [queue, eq, put, show v.val ≠ [] by simpa [Vec.length] using h]

private theorem little64 (b : BitVec 64) :
    b.toLEBytes.map BitVec.toNat = octets 8 b.toNat := by
  have h : b.toLEBytes.length = 8 := by simp [BitVec.toLEBytes_length]
  simpa only [List.take_of_length_le (Nat.le_of_eq h)] using little b 8 (by decide)

theorem copyWord (a : Std.Array Std.U8 8#usize) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 a.to_slice ⦃ v => v.val = a.val ⦄ := by
  apply WP.spec_mono (alloc.slice.Slice.to_vec_spec _ _ (by intros; rfl))
  intro v eq
  simpa [Array.to_slice, Vec.val] using congrArg Slice.val eq.symm

theorem unsigned (x : Std.U64) :
    (core.num.U64.to_le_bytes x).val.map UScalar.val = octets 8 x.val := by
  rw [core.num.U64.to_le_bytes, Array.from_val, List.map_map]
  exact little64 x.bv

theorem signed (x : Std.I64) :
    (core.num.I64.to_le_bytes x).val.map UScalar.val = octets 8 x.bv.toNat := by
  rw [core.num.I64.to_le_bytes, Array.from_val, List.map_map]
  exact little64 x.bv

private theorem extend (v : Vec Std.U8) (x : Std.U64)
    (room : v.val.length + 8 ≤ Std.Usize.max) :
    v.extend_from_slice core.clone.CloneU8 (core.num.U64.to_le_bytes x).to_slice
      ⦃ r => bytes r = bytes v ++ octets 8 x.val ⦄ := by
  unfold Vec.extend_from_slice
  split
  · apply WP.spec_bind (List.clone_spec (by intros; rfl))
    intro r eq
    simp [bytes, eq, Array.to_slice, unsigned]
  · rename_i h
    simp [Vec.length, Array.to_slice, Slice.length] at h
    omega

theorem serializeWords (words : Vec Std.U64) (v : Vec Std.U8)
    (room : v.val.length + 8 * words.val.length ≤ Std.Usize.max) :
    EditPlan.finish_loop words v ⦃ out =>
      bytes out = bytes v ++ serialize 8 false (words.val.map UScalar.val) ⦄ := by
  generalize eq : words.val = xs at *
  induction xs generalizing v words with
  | nil =>
    have stop : alloc.vec.into_iter.IteratorIntoIter.next (T := Std.U64) words = ok (none, words) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> rename_i he <;> simp_all [alloc.vec.into_iter.IntoIter]
    unfold EditPlan.finish_loop
    rw [loop.eq_1]
    simp [EditPlan.finish_loop.body, stop, alloc.vec.into_iter.IntoIter, serialize]
  | cons x xs ih =>
    have bound := words.property
    rw [eq, List.length_cons] at bound
    rw [List.length_cons] at room
    let tail := Vec.from xs (by omega)
    have next : alloc.vec.into_iter.IteratorIntoIter.next (T := Std.U64) words = ok (some x, tail) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> rename_i he <;> simp_all [alloc.vec.into_iter.IntoIter, tail]
    unfold EditPlan.finish_loop
    rw [loop.eq_1]
    simp only [EditPlan.finish_loop.body, next, alloc.vec.into_iter.IntoIter, lift, bind_ok]
    obtain ⟨r, run, data⟩ := returned (extend v x (by omega))
    have len := congrArg List.length data
    simp [octets] at len
    have rest := ih tail r (by simp [tail]) (by omega)
    simpa [lift, run, data, serialize, order, EditPlan.finish_loop, EditPlan.finish_loop.body,
      alloc.vec.into_iter.IntoIter] using rest

end Relr.Extracted.Edit
