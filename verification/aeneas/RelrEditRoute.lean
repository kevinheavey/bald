import RelrEditBytes
import RelrCollect

open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Edit
open decode alloc.vec

abbrev MapFn (F : Type) := core.ops.function.Fn F Std.U64 (Option Std.U64)
abbrev GoneFn (G : Type) := core.ops.function.Fn G Std.U64 Bool
abbrev Locate := Std.U64 → Option Std.U64

theorem routed {F : Type} (fn : MapFn F) (f : F) (locate : Locate)
    (mapEq : ∀ x, fn.call f x = ok (locate x)) (k : Std.U32) (r : Rela) :
    route fn r k f = ok (if packs k r then (locate r.offset).map (Route.Packed · r)
      else some (.Unpacked r)) := by
  cases h : locate r.offset <;>
    simp [route, eligible, mapEq, h] <;> split <;> rfl

theorem unpacked (p : EditPlan) (w : Writes) (r : Rela)
    (room : p.other.val.length < Std.Usize.max) :
    p.push (.Unpacked r) w ⦃ q v =>
      q.tags = p.tags ∧ q.places = p.places ∧ q.other.val = p.other.val ++ [r] ∧ v = w ⦄ := by
  simp only [EditPlan.push]
  apply WP.spec_bind (Vec.push_spec _ _ room)
  intro xs hx
  simp [hx]

end Relr.Extracted.Edit
