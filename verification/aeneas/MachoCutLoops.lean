import MachoInputWhole
import MachoLinkBaldPieces

/-! Runs that write into a list: through an index, or to each entry in turn. -/
open Aeneas Aeneas.Std Result ParseRun
namespace MachoCut
variable {T : Type}

/-- Take a step that returns a pair off a run. -/
macro "two " h:ident " with " x:ident y:ident e:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident; obtain ⟨⟨$x:ident,$y:ident⟩,$e:ident,$h:ident⟩ := $h:ident; try dsimp only at $h:ident))

/-- The same for three values. -/
macro "three " h:ident " with " x:ident y:ident z:ident e:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident; obtain ⟨⟨$x:ident,$y:ident,$z:ident⟩,$e:ident,$h:ident⟩ := $h:ident; try dsimp only at $h:ident))

theorem entry {s : Slice T} {i : Std.Usize} {x} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i eq
    cases same h
    simpa using eq

theorem got {s : Slice T} {i : Std.Usize} {x} (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok x) : s.val[i.val]? = x := by
  have h := same h
  rw [← h]; rfl

theorem one_less {a : Std.Usize} {o} (h : lift (Usize.checked_sub a 1#usize) = ok o) : (o = none ∧ a.val = 0) ∨ ∃ b, o = some b ∧ 0 < a.val ∧ b.val = a.val-1 := by
  have spec := Std.Usize.checked_sub_bv_spec a 1#usize
  cases same h
  cases e : Std.Usize.checked_sub a 1#usize with
  | none => rw [e] at spec; simp at spec; exact .inl ⟨rfl,by omega⟩
  | some b => rw [e] at spec; simp at spec; exact .inr ⟨b,rfl,by omega,by omega⟩

/-- An entry that may be changed, and the list with its new value. -/
theorem opened {s : Slice T} {i : Std.Usize} {x back} (h : Slice.index_mut_usize s i = ok (x,back)) :
    s.val[i.val]? = some x ∧ ∀ y, (back y).val = s.val.set i.val y := by
  unfold Slice.index_mut_usize at h
  peel h with z at_
  cases same h
  exact ⟨entry at_,fun y => by simp⟩

theorem opened_vec {v : alloc.vec.Vec T} {i : Std.Usize} {x back} (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  unfold alloc.vec.Vec.index_mut at h
  replace h := bind_ok.mp h
  obtain ⟨⟨z,b⟩,at_,h⟩ := h
  dsimp only at h
  cases same h
  obtain ⟨here,there⟩ := opened (s := v.slice) at_
  exact ⟨here,there⟩

theorem chosen : ∀ (l : List T) (i : Nat) (y : Option T), l.set_opt i y = match y with | none => l | some y => l.set i y
  | [], _, y => by cases y <;> simp [List.set_opt]
  | a :: l, 0, y => by cases y <;> simp [List.set_opt]
  | a :: l, i+1, y => by
    have := chosen l i y
    cases y <;> simp_all [List.set_opt]

/-- An entry that may be changed, if there is one. -/
theorem asked {s : Slice T} {i : Std.Usize} {x back} (h : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice T) s i = ok (x,back)) :
    s.val[i.val]? = x ∧ (back none).val = s.val ∧ ∀ y, (back (some y)).val = s.val.set i.val y := by
  have h := same h
  cases h
  exact ⟨rfl,by rw [Slice.set_opt_val_eq,chosen],fun y => by rw [Slice.set_opt_val_eq,chosen]⟩

theorem entry_vec {v : alloc.vec.Vec T} {i : Std.Usize} {x} (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x) : v.val[i.val]? = some x :=
  entry (s := v.slice) h

/-- Each entry of the second list comes from the one of the first at its place. -/
structure Every {U : Type} (R : Nat → T → U → Prop) (s : List T) (t : List U) : Prop where
  long : t.length = s.length
  each : ∀ i x y, s[i]? = some x → t[i]? = some y → R i x y

/-- A loop has replaced the first `k` entries of a list. -/
structure Walked (R : Nat → T → T → Prop) (s : Slice T) (k : Nat) (it : core.slice.iter.IterMut T) (back : core.slice.iter.IterMut T → core.slice.iter.IterMut T) : Prop where
  slice : it.slice = s
  place : it.i = k
  long : ∀ t : core.slice.iter.IterMut T, t.slice.val.length = s.val.length → (back t).slice.val.length = s.val.length
  rest : ∀ t : core.slice.iter.IterMut T, t.slice.val.length = s.val.length → ∀ i, k ≤ i → (back t).slice.val[i]? = t.slice.val[i]?
  first : ∀ t : core.slice.iter.IterMut T, t.slice.val.length = s.val.length → ∀ i x y, i < k → s.val[i]? = some x → (back t).slice.val[i]? = some y → R i x y

theorem Walked.start (R : Nat → T → T → Prop) (s : Slice T) : Walked R s 0 ⟨s,0⟩ fun im => im :=
  ⟨rfl,rfl,fun _ h => h,fun _ _ _ _ => rfl,fun _ _ _ _ _ lt => by omega⟩

theorem Walked.done {R : Nat → T → T → Prop} {s : Slice T} {k it back} (at_ : Walked R s k it back) (past : s.val.length ≤ k) : Every R s.val (back it).slice.val :=
  have same_ : it.slice.val.length = s.val.length := by rw [at_.slice]
  ⟨at_.long it same_,fun i x y hx hy => at_.first it same_ i x y (by have := (List.getElem?_eq_some_iff.mp hx).1; omega) hx hy⟩

theorem written (s : Slice T) (i : Nat) (y : T) : (s.setAtNat i y).val = s.val.set i y := by simp [Slice.setAtNat]

/-- One step of the loop. -/
theorem Walked.next {R : Nat → T → T → Prop} {s : Slice T} {k it back} (at_ : Walked R s k it back) {o it' put_} (h : core.slice.iter.IteratorIterMut.next it = ok (o,it',put_)) :
    (o = none ∧ s.val.length ≤ k ∧ Every R s.val (back (put_ it' none)).slice.val) ∨
      ∃ x, o = some x ∧ s.val[k]? = some x ∧ it'.i = k+1 ∧ ∀ y, R k x y → Walked R s (k+1) it' fun im => back (put_ im (some y)) := by
  obtain ⟨l,j⟩ := it
  obtain rfl : l = s := at_.slice
  obtain rfl : j = k := at_.place
  unfold core.slice.iter.IteratorIterMut.next at h
  by_cases lt : j < l.val.length
  · rw [_root_.dite_eq_left (show j < l.len.val from lt)] at h
    cases same h
    have here := List.getElem?_eq_getElem lt
    refine .inr ⟨_,rfl,here,rfl,fun y good => ⟨rfl,rfl,fun t long => ?_,fun t long i le => ?_,fun t long i x z less hx hz => ?_⟩⟩
    all_goals
      dsimp only at *
      have long' : (t.slice.setAtNat j y).val.length = l.val.length := by simpa using long
    · exact at_.long _ long'
    · rw [at_.rest _ long' i (by omega)]
      rw [written,List.getElem?_set_ne (by omega)]
    · by_cases old : i < j
      · exact at_.first _ long' i x z old hx hz
      · obtain rfl : i = j := by omega
        rw [at_.rest _ long' i (by omega)] at hz
        rw [written,List.getElem?_set_self (by omega)] at hz
        rw [here] at hx
        cases hx; cases hz; exact good
  · rw [_root_.dite_eq_right (show ¬j < l.len.val from lt)] at h
    cases same h
    exact .inl ⟨rfl,by omega,at_.done (by omega)⟩

theorem filled {inst : core.clone.Clone T} {x : T} {n : Std.Usize} {v} (copy : inst.clone x = ok x) (h : alloc.vec.from_elem_global inst x n = ok v) : v.val = List.replicate n.val x := by
  have spec := alloc.vec.from_elem_global_spec inst x n copy
  rw [h] at spec
  simp only [WP.spec_ok] at spec
  exact spec.1

theorem deref_is (v : alloc.vec.Vec T) : v.deref = v.slice := by
  apply Slice.ext; simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]

theorem fresh_copy (i : core.clone.Clone T) : (core.clone.CloneallocvecVec i).clone (alloc.vec.Vec.new T) = ok (alloc.vec.Vec.new T) := by
  show alloc.vec.CloneVec.clone i _ = _
  have empty : (alloc.vec.Vec.new T).slice.val = [] := by simp [alloc.vec.Vec.new,alloc.vec.Vec.from]
  obtain ⟨s,run,same_⟩ := Straight.result (Slice.clone_spec (clone := i.clone) (s := (alloc.vec.Vec.new T).slice) (by rw [empty]; simp))
  unfold alloc.vec.CloneVec.clone
  rw [run,bind_tc_ok,← same_]

/-- One element after another, with a flag that tells whether all are empty. -/
theorem all_empty {pred : core.ops.function.FnMut Unit (alloc.vec.Vec T) Bool} (test : ∀ x, pred.call_mut () x = ok (decide (x.val = []),())) {s : Slice (alloc.vec.Vec T)} {r}
    (h : core.slice.iter.IteratorSliceIter.all pred ⟨s,0⟩ () = ok r) : r.1 = true → ∀ x ∈ s.val, x.val = [] := by
  rw [core.slice.iter.IteratorSliceIter.all_eq pred () _ test] at h
  cases same h
  intro yes x m
  simpa using List.all_eq_true.mp yes x m
end MachoCut
