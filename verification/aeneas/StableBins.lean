import StableRank
import WasmCut
import OverflowMode

/-! The two five-element arrays use the same checked access and write
operations. A partially built prefix table constrains only earlier slots. -/
open Aeneas Aeneas.Std Result
namespace Wasm.Stable

abbrev Bins := Std.Array Std.Usize 5#usize

def tracks (a : Bins) (n : Nat) (f : Nat → Nat) :=
  ∀ r, r < n → ∃ x : Std.Usize, a.val[r]? = some x ∧ x.val = f r

theorem empty : tracks (Std.Array.repeat 5#usize 0#usize) 5 (same []) := by
  intro r lt
  exact ⟨0#usize,by rw [Std.Array.repeat_val,List.getElem?_replicate,ite_eq_left (show r < 5#usize.val from lt)],rfl⟩

theorem read (a : Bins) (i : Std.Usize) {x : Std.Usize} (hit : a.val[i.val]? = some x) :
    Std.Array.index_usize a i = ok x ∧ Std.Array.index_mut_usize a i = ok (x,a.set i) := by
  obtain ⟨valid,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  obtain ⟨_,run,rfl⟩ := Cut.returned (Std.Array.index_usize_spec a i valid)
  obtain ⟨⟨v,back⟩,get,rfl,rfl⟩ := Cut.returned (Std.Array.index_mut_usize_spec a i valid)
  exact ⟨run,get⟩

theorem write (a : Bins) (i n : Std.Usize) (lt : i.val < 5) :
    Std.Array.update a i n = ok (a.set i n) := by
  have valid : i.val < a.val.length := by simpa using lt
  obtain ⟨_,run,rfl⟩ := Cut.returned (Std.Array.update_spec a i n valid)
  exact run

theorem grow {a : Bins} {i n : Std.Usize} {f : Nat → Nat}
    (h : tracks a i.val f) (total : n.val = f i.val) (lt : i.val < 5) :
    tracks (a.set i n) (i.val+1) f := by
  intro r bound
  rw [Std.Array.set_val_eq]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ bound) with earlier | rfl
  · rw [List.getElem?_set_ne earlier.ne']
    exact h _ earlier
  · exact ⟨n,List.getElem?_set_self (by simpa using lt),total⟩

theorem bump {a : Bins} {i : Std.Usize} {f g : Nat → Nat}
    (h : tracks a 5 f) (lt : i.val < 5) (fits : f i.val < Std.Usize.max)
    (effect : ∀ j, g j = f j + if i.val = j then 1 else 0) :
    ∃ x v : Std.Usize, a.val[i.val]? = some x ∧ x.val = f i.val ∧
      (x + 1#usize = ok v ∧ lift (Std.Usize.wrapping_add x 1#usize) = ok v) ∧
      tracks (a.set i v) 5 g := by
  obtain ⟨x,hit,val⟩ := h _ lt
  obtain ⟨v,add,eq⟩ := Cut.returned (Std.Usize.add_spec (x := x) (y := 1#usize) (by simp; omega))
  refine ⟨x,v,hit,val,OverflowMode.liftAddSize add,?_⟩
  intro r bound
  rw [Std.Array.set_val_eq,effect]
  by_cases atI : i.val = r
  · subst r
    exact ⟨v,List.getElem?_set_self (by simpa using lt),by simp [eq,val]⟩
  · rw [List.getElem?_set_ne atI,ite_eq_right atI,Nat.add_zero]
    exact h r bound

#print axioms empty
#print axioms read
#print axioms write
#print axioms grow
#print axioms bump
end Wasm.Stable
