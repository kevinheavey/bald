import RelrEditBytes
import RelrCollect

open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Edit
open decode alloc.vec

abbrev MapFn (F : Type) := core.ops.function.Fn F Std.U64 (Option Std.U64)
abbrev GoneFn (G : Type) := core.ops.function.Fn G Std.U64 Bool
abbrev Locate := Std.U64 → Option Std.U64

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

theorem routed {F : Type} (fn : MapFn F) (f : F) (locate : Locate)
    (mapEq : ∀ x, fn.call f x = ok (locate x)) (k : Std.U32) (r : Rela) :
    route fn r k f = ok (if packs k r then (locate r.offset).map (Route.Packed · r)
      else some (.Unpacked r)) := by
  cases h : locate r.offset <;>
    simp [route, eligible, mapEq, h] <;> split <;> rfl

theorem packed (p : EditPlan) (w : Writes) (r : Rela) (dest : Std.U64)
    (room : p.places.val.length < Std.Usize.max) (space : w.bytes.val.length < Std.Usize.max) :
    p.push (.Packed dest r) w ⦃ q v =>
      q.tags = p.tags ∧ q.places.val = p.places.val ++ [r.offset] ∧ q.other = p.other ∧
      queue v = queue w ++ [(dest.val, octets 8 r.addend.bv.toNat)] ⦄ := by
  simp only [EditPlan.push, lift, bind_ok]
  apply WP.spec_bind (copyWord _)
  intro b hb
  apply WP.spec_bind (enqueue w dest b space)
  intro v hv
  apply WP.spec_bind (Vec.push_spec _ _ room)
  intro xs hx
  simp [hx, hv, bytes, hb, signed, put, octets]

theorem unpacked (p : EditPlan) (w : Writes) (r : Rela)
    (room : p.other.val.length < Std.Usize.max) :
    p.push (.Unpacked r) w ⦃ q v =>
      q.tags = p.tags ∧ q.places = p.places ∧ q.other.val = p.other.val ++ [r] ∧ v = w ⦄ := by
  simp only [EditPlan.push]
  apply WP.spec_bind (Vec.push_spec _ _ room)
  intro xs hx
  simp [hx]

end Relr.Extracted.Edit
