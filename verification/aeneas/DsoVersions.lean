import Dynamic
import ParseRun

/-! The tables of versions by index. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic.bald_dso_tables

/-- The value of an index. -/
def held {T : Type} (l : List (Option T)) (i : Nat) : Option T := l[i]?.join

theorem held_none {T : Type} {l : List (Option T)} {i : Nat} (h : l.length ≤ i) : held l i = none := by
  simp [held,List.getElem?_eq_none h]

theorem held_resize {T : Type} (l : List (Option T)) (n i : Nat) (h : l.length ≤ n) : held (l.resize n none) i = held l i := by
  have eq : l.resize n none = l ++ List.replicate (n - l.length) none := by
    simp [List.resize,List.take_of_length_le h]
  unfold held
  rw [eq,List.getElem?_append]
  split
  · rfl
  · rw [List.getElem?_eq_none (l := l) (by omega)]
    rw [List.getElem?_replicate]
    split <;> rfl

theorem held_set {T : Type} (l : List (Option T)) (k i : Nat) (x : T) (h : k < l.length) :
    held (l.set k (some x)) i = if i = k then some x else held l i := by
  unfold held
  by_cases e : i = k
  · subst e; simp [h]
  · rw [List.getElem?_set_ne (Ne.symm e),ite_eq_right e]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A value replaces the one that its index had, and no other one changes. -/
theorem put_exact {T : Type} (copy : core.marker.Copy T) {l m : alloc.vec.Vec (Option T)} {k : Std.U16} {x : T}
    (h : put_version copy l k x = ok m) (i : Nat) : held m.val i = if i = k.val then some x else held l.val i := by
  have store {w : alloc.vec.Vec (Option T)} {j : Std.Usize} (at_ : j.val = k.val)
      (h : (do
        let (_,back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option T)) w j
        ok (back (some x))) = ok m) (same_ : ∀ i, held w.val i = held l.val i) :
      held m.val i = if i = k.val then some x else held l.val i := by
    rw [alloc.vec.Vec.index_mut_slice_index] at h
    peel h with p found
    unfold alloc.vec.Vec.index_mut_usize at found
    peel found with y read
    obtain rfl := same found
    obtain rfl := same h
    have lt : j.val < w.val.length := by
      by_contra no
      simp [alloc.vec.Vec.index_usize,List.getElem?_eq_none (Nat.le_of_not_lt no)] at read
    rw [show (w.set j (some x)).val = w.val.set j.val (some x) by simp,held_set _ _ _ _ lt,at_,same_]
  have wide : (core.convert.num.FromUsizeU16.from k).val = k.val := by simp
  unfold put_version at h
  peel h with k1 same_
  obtain rfl := same same_
  peel h with w room
  refine store wide h fun i => ?_
  rcases tested room with ⟨past,room⟩ | ⟨_,room⟩
  · peel room with i1 next
    have small := k.hBounds
    have top : k.val + 1 ≤ Std.Usize.max := by scalar_tac
    obtain ⟨n,add1,add2,n_⟩ := Straight.plusSize (core.convert.num.FromUsizeU16.from k) 1#usize (by rw [wide]; exact top)
    have i1_ : i1.val = k.val + 1 := by
      have : i1 = n := by
        first
          | exact same (next.symm.trans add1)
          | exact same (next.symm.trans (congrArg ok add2))
      rw [this,n_,wide]; rfl
    have grown := alloc.vec.Vec.resize_spec (core.clone.CloneOption copy.cloneInst) l i1 none (by rfl)
    rw [room] at grown
    have grown : w.val = l.val.resize i1.val none := by simpa using grown
    rw [grown,held_resize]
    have : l.val.length ≤ k.val := by simpa [wide] using past
    omega
  · rw [same room]

#print axioms put_exact
end bald_dynamic.bald_dso_tables
