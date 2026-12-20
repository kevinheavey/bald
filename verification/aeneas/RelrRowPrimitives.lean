import BaldElfRelr.Funs
import RelrOctets

/-! The five row mutation checks re-extract just these primitives.
Keep the proofs independent of the rest of the translated editor. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Edit
open decode alloc.vec

theorem nativeRow (r : RawRela) :
    Rela.from_le r = Rela.Insts.CoreConvertFromRawRela.from r := by
  cases r
  simp [Rela.from_le, core.num.U64.native_identity, core.num.I64.native_identity, lift]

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

theorem copyWord (a : Std.Array Std.U8 8#usize) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 a.to_slice ⦃ v => v.val = a.val ⦄ := by
  apply WP.spec_mono (alloc.slice.Slice.to_vec_spec _ _ (by intros; rfl))
  intro v eq
  simpa [Array.to_slice, Vec.val] using congrArg Slice.val eq.symm

def packs (k : Std.U32) (r : Rela) : Prop :=
  r.kind = k ∧ r.sym = 0#u32 ∧ r.offset.val % 2 = 0

instance (k : Std.U32) (r : Rela) : Decidable (packs k r) := by unfold packs; infer_instance

theorem eligible (k : Std.U32) (r : Rela) : packable r k = ok (decide (packs k r)) := by
  have bit : r.offset &&& 1#u64 = 0#u64 ↔ r.offset.val % 2 = 0 := by
    have eq : (r.offset &&& 1#u64).val = r.offset.val % 2 := by
      change (r.offset.bv &&& (1 : BitVec 64)).toNat = _
      rw [BitVec.toNat_and]
      exact Nat.and_one_is_mod _
    exact ⟨fun h => by rw [← eq, h]; rfl, fun h => UScalar.eq_of_val_eq (eq.trans h)⟩
  by_cases kind : r.kind = k <;> by_cases sym : r.sym = 0#u32 <;>
    simp [packable, packs, kind, sym, lift, bit]

-- Normalize the wrapping arithmetic in the X79 variant too. Its proof
-- then stops at the byte equality itself.
section
attribute [local simp] core.num.I64.wrapping_neg

theorem packed (p : EditPlan) (w : Writes) (r : Rela) (dest : Std.U64)
    (room : p.places.val.length < Std.Usize.max) (space : w.bytes.val.length < Std.Usize.max) :
    p.push (.Packed dest r) w ⦃ q v =>
      q.tags = p.tags ∧ q.places.val = p.places.val ++ [r.offset] ∧ q.other = p.other ∧
      queue v = queue w ++ [(dest.val, octets 8 r.addend.bv.toNat)] ⦄ := by
  simp [EditPlan.push, lift]
  apply WP.spec_bind (copyWord _)
  intro b hb
  apply WP.spec_bind (enqueue w dest b space)
  intro v hv
  apply WP.spec_bind (Vec.push_spec _ _ room)
  intro xs hx
  simp [hx, hv, bytes, hb, signed, put, octets]

end

theorem capacity (a : Area) (used : Std.U64) :
    a.with_used used = ok (if used.val ≤ a.capacity.val then some { a with used } else none) := by
  simp [Area.with_used, core.bool.Bool.then_some]

#print axioms nativeRow
#print axioms packed
#print axioms eligible
#print axioms capacity
end Relr.Extracted.Edit
