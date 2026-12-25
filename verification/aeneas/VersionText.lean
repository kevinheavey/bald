import LayoutDynStrings
import MapLooks
import PartialLoop
import Straight

/-! What the code for symbol versions does with names and numbers. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open PartialLoop (Gives)
open MapLooks (look)
namespace VersionText
variable {N : Type} [DecidableEq N]

/-- What the code may do with a name: read its bytes and compare it. `&[u8]` does this. -/
structure Plain (inst : needs.Name N) (bytes : N → Slice Std.U8) : Prop where
  read : ∀ n, inst.coreconvertAsRefSelfSliceU8Inst.as_ref n = ok (bytes n)
  same : ∀ a b, inst.corecmpEqInst.partialEqInst.eq a b = ok (decide (a = b))

/-- What `insert` does. -/
theorem inserted {K V : Type} [DecidableEq K] (eq : core.cmp.Eq K) (k : K) (same : ∀ x, eq.partialEqInst.eq k x = ok (decide (k = x)))
    (hash : core.hash.Hash K) {S H : Type} (build : core.hash.BuildHasher S H) (m : std.collections.hash.map.HashMap K V) (v : V) :
    Gives (std.collections.hash.map.HashMap.insert eq hash build m k v) fun r => ∀ j, look r.2 j = if j = k then some v else look m j := by
  unfold std.collections.hash.map.HashMap.insert
  simp only [MapLooks.found eq m k same,MapLooks.filtered eq.partialEqInst.eq k same,bind_ok]
  refine Gives.ret fun j => ?_
  dsimp only
  have := MapLooks.look_push (⟨m.entries.filter fun e => decide (k ≠ e.1)⟩ : std.collections.hash.map.HashMap K V) k j v
  dsimp only at this
  rw [this,MapLooks.look_without]
  by_cases x : j = k <;> simp [x]

/-- Both forms of `+`: one stops at an overflow, the other wraps. -/
theorem plus16 (x y : Std.U16) (h : x.val + y.val ≤ Std.U16.max) : ∃ z, x + y = ok z ∧ Std.U16.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  have run := Straight.add x y (by scalar_tac)
  have := UScalar.add_equiv x y
  rw [run] at this
  exact ⟨_,run,rfl,this.2.1⟩

/-- Names are byte strings in Bald, which are read and compared as they are. -/
theorem names_plain : Plain Shared0SliceU8.Insts.Bald_layout_dyn_stringsNeedsName id := by
  refine ⟨fun n => ?_,fun a b => ?_⟩
  · simp
  · change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = _
    rw [core.slice.cmp.PartialEqSlice.eq_u8]
    have same : (a.val.map UScalar.val = b.val.map UScalar.val) ↔ a = b :=
      (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff.trans (Slice.eq_iff a b).symm
    congr 1
    rw [Bool.eq_iff_iff]
    simp [same]

#print axioms names_plain
end VersionText
