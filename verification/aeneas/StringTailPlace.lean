import StringTail
import PartialLoop
import WasmCut

/-! Names that end others share their bytes. `build` is what the names add to the table, and each name can be read there.
Nothing here depends on the order of the names. -/
open Aeneas Aeneas.Std Result bald_string_tail PartialLoop
namespace StringTailPlace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Bytes := List Std.U8

theorem same {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h
theorem lifted {α : Type} {x y : α} (h : lift x = ok y) : y = x := (same h).symm

theorem plus {x y z : Std.Usize} (h : x + y = ok z ∨ lift (Std.Usize.wrapping_add x y) = ok z) (le : x.val+y.val ≤ Std.Usize.max) :
    z.val = x.val+y.val := by
  obtain ⟨w, run, wrapped, v⟩ := Straight.plusSize x y le
  rcases h with h | h
  · rw [run] at h; rw [← same h, v]
  · rw [lifted h, wrapped, v]

theorem minus {x y z : Std.Usize} (h : x - y = ok z ∨ lift (Std.Usize.wrapping_sub x y) = ok z) (le : y.val ≤ x.val) : z.val = x.val-y.val := by
  obtain ⟨w, run, wrapped, v⟩ := Straight.minusSize x y le
  rcases h with h | h
  · rw [run] at h; rw [← same h, v]
  · rw [lifted h, wrapped, v]

/-! ## The table -/

/-- The name at a place of the sorted list. -/
def text (s : Sorted) (i : Nat) : Bytes := ((s.keys.val[i]?.bind fun k => s.names.val[k.2.val]?).map (·.val)).getD []

/-- It gets bytes of its own. -/
def Owns (s : Sorted) (i : Nat) : Prop := i = 0 ∨ ¬ text s i <:+ text s (i-1)

open Classical in
noncomputable def added (s : Sorted) (i : Nat) : Bytes := if Owns s i then text s i ++ [0#u8] else []

/-- What the first names add to the table. -/
noncomputable def build (s : Sorted) : Nat → Bytes
  | 0 => []
  | n+1 => build s n ++ added s n

/-- **Each name ends what is there when it has had its turn.** -/
theorem build_ends (s : Sorted) (i : Nat) : text s i ++ [0#u8] <:+ build s (i+1) := by
  induction i with
  | zero => simp [build, added, Owns]
  | succ i ih =>
    by_cases own : Owns s (i+1)
    · simp only [build, added, ite_eq_left own]
      exact List.suffix_append _ _
    · have shares : text s (i+1) <:+ text s i := by
        simp only [Owns, not_or, not_not] at own
        exact own.2
      have : build s (i+1+1) = build s (i+1) := by
        rw [build, added, ite_eq_right own, List.append_nil]
      rw [this]
      obtain ⟨p, hp⟩ := shares
      exact .trans ⟨p, by rw [← List.append_assoc, hp]⟩ ih

theorem build_mono (s : Sorted) {i j : Nat} (le : i ≤ j) : build s i <+: build s j := by
  induction j, le using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih => exact ih.trans (List.prefix_append _ _)

theorem build_room (s : Sorted) (i : Nat) : (text s i).length+1 ≤ (build s (i+1)).length := by
  have := (build_ends s i).length_le
  simpa using this

/-! ## One name -/

theorem at_ok {α : Type} {s : Slice α} {i : Std.Usize} : Gives (Slice.index_usize s i) fun x => s.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · next y eq =>
    cases same ran
    simpa using eq

theorem one_ : (1#usize : Std.Usize).val = 1 := by simp

theorem widen (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  simp only [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem name_ok (s : Sorted) (i : Std.Usize) : Gives (Sorted.name s i) fun n => n.val = text s i.val ∧ i.val < s.keys.val.length := by
  unfold Sorted.name
  refine Gives.step fun ⟨_, id⟩ key => Gives.step fun wide cast n run => ?_
  have key := at_ok _ key
  have n_ := at_ok _ run
  rw [lifted cast, widen] at n_
  refine ⟨?_, (List.getElem?_eq_some_iff.mp key).1⟩
  simp [text, key, n_]

theorem ends (p n : Slice Std.U8) :
    core.slice.Slice.ends_with core.cmp.PartialEqU8 p n = ok (decide (n.val <:+ p.val)) := by
  unfold core.slice.Slice.ends_with
  by_cases h : n.length ≤ p.length
  · rw [ite_eq_left h,core.slice.cmp.PartialEqSlice.eq_u8]
    congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,(List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff,decide_eq_true_eq,
      List.suffix_iff_eq_drop,Slice.from_val]
  · rw [ite_eq_right h]
    congr 1
    refine (decide_eq_false fun s => h s.length_le).symm

theorem owner_ok (s : Sorted) (i : Std.Usize) : Gives (Sorted.owner s i) fun b => b = true ↔ Owns s i.val := by
  unfold Sorted.owner
  split
  · next h => subst h; exact .ret (by simp [Owns])
  · next h =>
    have pos : i.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
    refine Gives.step fun j less => Gives.step fun a before => Gives.step fun b here => ?_
    have j_is := minus (x := i) (y := 1#usize) (by first | exact .inl less | exact .inr less) (by have := one_; omega)
    rw [ends]
    refine Gives.step fun e is => .ret ?_
    cases same is
    rw [decide_eq_true_eq, decide_eq_true_eq, (name_ok s _ _ before).1, (name_ok s _ _ here).1, j_is]
    simp [Owns, pos]

/-! ## A chunk of names -/

/-- The next number of a range, if there is one. -/
theorem next_ok (r : core.ops.range.Range Std.Usize) : Gives (core.iter.range.IteratorRange.next core.iter.range.StepUsize r) fun o =>
    (o.1 = none ∧ o.2 = r ∧ r.end.val ≤ r.start.val) ∨
      (o.1 = some r.start ∧ r.start.val < r.end.val ∧ o.2.end = r.end ∧ o.2.start.val = r.start.val+1) := by
  obtain ⟨a, b⟩ := r
  by_cases h : a.val < b.val
  · have small : a.val < UScalar.max .Usize := by
      have := UScalar.hmax b
      rw [UScalar.max]
      omega
    intro o ran
    simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
      core.iter.range.UScalarStep.forward_checked,h,small] at ran
    subst ran
    exact .inr ⟨rfl, h, rfl, rfl⟩
  · intro o ran
    simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h] at ran
    subst ran
    exact .inl ⟨rfl, rfl, by simpa using h⟩

theorem grows (s : Sorted) (i : Nat) : (Owns s i → (build s (i+1)).length = (build s i).length+((text s i).length+1)) ∧
    (¬ Owns s i → build s (i+1) = build s i) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [build, added, h]

/-- **The size of a chunk** is what its names add. -/
theorem size_ok (s : Sorted) (r : core.ops.range.Range Std.Usize) (le : r.start.val ≤ r.end.val)
    (fits : ∀ i ≤ s.keys.val.length, (build s i).length ≤ Std.Usize.max) :
    Gives (Sorted.size s r) fun z => (build s r.start.val).length+z.val = (build s r.end.val).length := by
  unfold Sorted.size Sorted.size_loop
  refine Gives.loops (fun x => x.1.end = r.end ∧ x.1.start.val ≤ r.end.val ∧
    (build s r.start.val).length+x.2.val = (build s x.1.start.val).length) ?_ ⟨rfl, le, by simp⟩
  rintro ⟨it, z⟩ ⟨end_, le, sum⟩
  unfold Sorted.size_loop.body
  refine Gives.step fun ⟨o, it'⟩ next => ?_
  rcases next_ok _ _ next with ⟨rfl, rfl, done_⟩ | ⟨rfl, lt, end', start'⟩
  · refine .ret ?_
    dsimp only at sum le end_ done_ ⊢
    rw [sum, show it'.start.val = r.end.val by rw [end_] at done_; omega]
  · dsimp only at sum end_ end' start' lt ⊢
    refine Gives.step fun b own => ?_
    have own := owner_ok s _ _ own
    split
    · next yes =>
      refine Gives.step fun n called => Gives.step fun a one => Gives.step fun z' more => .ret ?_
      obtain ⟨n_, inside⟩ := name_ok s _ _ called
      have size := (grows s it.start.val).1 (own.mp yes)
      have room := fits (it.start.val+1) inside
      have len : n.len.val = (text s it.start.val).length := by rw [← n_]; simp
      have a_ := plus (x := n.len) (y := 1#usize) (by first | exact .inl one | exact .inr one) (by have := one_; omega)
      have z_ := plus (x := z) (y := a) (by first | exact .inl more | exact .inr more) (by have := one_; omega)
      refine ⟨end'.trans end_, by rw [end_] at lt; dsimp only; omega, ?_⟩
      dsimp only
      rw [start', size, z_, a_, len]
      have := one_
      omega
    · next no =>
      refine .ret ⟨end'.trans end_, by rw [end_] at lt; dsimp only; omega, ?_⟩
      dsimp only
      rw [start', (grows s it.start.val).2 (fun h => no (own.mpr h)), sum]

/-- Some of a slice, and the slice with other contents there. -/
theorem lent {α : Type} (s : Slice α) (a b : Std.Usize) :
    Gives (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s ⟨a, b⟩) fun o =>
      a.val ≤ b.val ∧ b.val ≤ s.val.length ∧ ∀ t : Slice α, t.val.length = b.val-a.val → (o.2 t).val = s.val.take a.val ++ t.val ++ s.val.drop b.val := by
  rintro ⟨sub, back⟩ h
  have inside : a.val ≤ b.val ∧ b.val ≤ s.val.length := by
    by_contra out
    change core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨a, b⟩ s = _ at h
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at h
    split at h
    next x => simp only [UScalar.le_equiv] at x; exact out ⟨x.1, by simpa using x.2⟩
    · simp at h
  obtain ⟨⟨sub', back'⟩, run, len⟩ : ∃ x : Slice α × (Slice α → Slice α),
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨a, b⟩ s = ok x ∧ ∀ t, x.2 t = s.setSlice! a.val t.val := by
    obtain ⟨x, run, _, _, three⟩ := Straight.result
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ s (by scalar_tac) (by scalar_tac))
    exact ⟨x, run, three⟩
  change core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨a, b⟩ s = _ at h
  rw [run] at h
  cases same h
  refine ⟨inside.1, inside.2, fun t size => ?_⟩
  rw [show (sub, back).2 t = _ from len t, Slice.setSlice!_val]
  unfold List.setSlice!
  have fits : min t.val.length (s.val.length-a.val) = t.val.length := by omega
  dsimp only
  rw [fits, List.take_length, show a.val+t.val.length = b.val by omega]

theorem cell_ok {α : Type} (s : Slice α) (i : Std.Usize) : Gives (Slice.index_mut_usize s i) fun r => i.val < s.val.length ∧ ∀ y, (r.2 y).val = s.val.set i.val y := by
  unfold Slice.index_mut_usize
  refine Gives.step fun x ran => .ret ⟨(List.getElem?_eq_some_iff.mp (at_ok _ ran)).1, fun y => by simp⟩

theorem cast64 (n : Std.Usize) : (UScalar.cast .U64 n).val = n.val := by
  have small : n.val ≤ Std.Usize.max := by scalar_tac
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small ?_)
  rcases System.Platform.numBits_eq with e | e <;> simp [Std.Usize.max, Std.Usize.numBits, UScalarTy.numBits, e]

theorem wrote {α : Type} (a b c : List α) {x : α} (lt : (a ++ b).length < (a ++ b ++ c).length) :
    ((a ++ b ++ c).set (a ++ b).length x).take ((a ++ b).length+1) = a ++ b ++ [x] := by
  cases c with
  | nil => simp at lt
  | cons y c =>
    rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero, List.take_append, List.take_of_length_le (Nat.le_succ _)]
    simp

theorem andThen {α β : Type} {m : Result α} {f : α → Result β} {p : α → Prop} {post : β → Prop} (h : Gives m p)
    (k : ∀ x, p x → Gives (f x) post) : Gives (m >>= f) post := Gives.step fun x ran => k x (h x ran)

/-- The offsets of these names lead to their last bytes, which are followed by a NUL. -/
def Led (s : Sorted) (offsets : Std.Usize → Std.U64 → Bool) (start a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → ∃ k slot x, s.keys.val[i]? = some k ∧ slot.val = k.2.val ∧ offsets slot x = true ∧
    x.val+(text s i).length+1 = start+(build s (i+1)).length

/-- **The names of a chunk are in the table,** and each offset leads to its name. -/
theorem place_ok (s : Sorted) (r : core.ops.range.Range Std.Usize) (le : r.start.val ≤ r.end.val) (start : Nat) (base : Std.Usize)
    (room : Slice (Option Std.U8)) (offsets : Std.Usize → Std.U64 → Bool) (base_ : base.val = start+(build s r.start.val).length)
    (fits : ∀ i ≤ s.keys.val.length, start+(build s i).length ≤ Std.Usize.max) :
    Gives (Sorted.place s r base room offsets) fun o =>
      (build s r.start.val).map some ++ o.1.val = (build s r.end.val).map some ∧
      Led s offsets start r.start.val r.end.val := by
  unfold Sorted.place Sorted.place_loop
  refine andThen (p := fun x => x.1.val.length = room.val.length ∧ (build s r.start.val).length+x.2.val = (build s r.end.val).length ∧
      (build s r.start.val).map some ++ x.1.val.take x.2.val = (build s r.end.val).map some ∧ Led s offsets start r.start.val r.end.val)
    (Gives.loops (fun x => x.1.end = r.end ∧ r.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ r.end.val ∧ x.2.1.val.length = room.val.length ∧
      (build s r.start.val).length+x.2.2.val = (build s x.1.start.val).length ∧
      (build s r.start.val).map some ++ x.2.1.val.take x.2.2.val = (build s x.1.start.val).map some ∧
      Led s offsets start r.start.val x.1.start.val) ?_ ⟨rfl, Nat.le_refl _, le, rfl, by simp, by simp, fun i a b => by dsimp only at b; omega⟩) ?_
  · rintro ⟨it, cur, used⟩ ⟨end_, from_, le, len, sum, holds, led⟩
    unfold Sorted.place_loop.body
    dsimp only at end_ from_ le len sum holds led ⊢
    refine Gives.step fun ⟨o, it'⟩ next => ?_
    rcases next_ok _ _ next with ⟨rfl, rfl, done_⟩ | ⟨rfl, lt, end', start'⟩
    · refine .ret ?_
      dsimp only at done_ end_ le
      have : it'.start.val = r.end.val := by rw [end_] at done_; omega
      exact ⟨len, by rw [sum, this], by rw [holds, this], this ▸ led⟩
    dsimp only at end' start' lt ⊢
    refine Gives.step fun n called => Gives.step fun b own => ?_
    have own := owner_ok s _ _ own
    obtain ⟨n_, inside⟩ := name_ok s _ _ called
    have room_ := fits (it.start.val+1) inside
    have ends_ := build_room s it.start.val
    have size : n.len.val = (text s it.start.val).length := by rw [← n_]; simp
    refine andThen (p := fun x => x.1.val.length = room.val.length ∧ (build s r.start.val).length+x.2.val = (build s (it.start.val+1)).length ∧
      (build s r.start.val).map some ++ x.1.val.take x.2.val = (build s (it.start.val+1)).map some) ?_ ?_
    · split
      · next yes =>
        have yes := own.mp yes
        have more := (grows s it.start.val).1 yes
        refine Gives.step fun a one => Gives.step fun ⟨sub, back⟩ part => Gives.step fun ⟨copy, back'⟩ write => ?_
        have a_ := plus (x := used) (y := n.len) (by first | exact .inl one | exact .inr one) (by omega)
        obtain ⟨_, a_room, back_⟩ := lent _ _ _ _ part
        unfold core.mem.maybe_uninit.SliceMaybeUninit.write_copy_of_slice at write
        split at write
        case isFalse => simp at write
        cases same write
        refine Gives.step fun c two => Gives.step fun d three => Gives.step fun e four => Gives.step fun ⟨mu, back''⟩ cell => ?_
        have c_ := plus (x := n.len) (y := 1#usize) (by first | exact .inl two | exact .inr two) (by have := one_; omega)
        have d_ := plus (x := used) (y := c) (by first | exact .inl three | exact .inr three) (by have := one_; omega)
        have e_ := minus (x := d) (y := 1#usize) (by first | exact .inl four | exact .inr four) (by have := one_; omega)
        rw [one_] at c_ e_
        have n_len : n.val.length = n.len.val := by simp
        have body := back_ (.from (n.val.map some) (by simp)) (by rw [Slice.from_val, List.length_map]; omega)
        obtain ⟨in_, back''_⟩ := cell_ok _ _ _ cell
        refine Gives.step fun ⟨z, wb⟩ zero => ?_
        unfold core.mem.maybe_uninit.MaybeUninit.write at zero
        cases same zero
        refine .ret ⟨?_, ?_, ?_⟩
        · dsimp only
          rw [back''_, List.length_set, body]
          simp only [Slice.from_val, List.length_append, List.length_take, List.length_drop, List.length_map]
          omega
        · dsimp only; omega
        · dsimp only
          rw [back''_, body]
          have t_len : (cur.val.take used.val).length = used.val := by rw [List.length_take]; omega
          have at_ : e.val = (cur.val.take used.val ++ n.val.map some).length := by
            rw [List.length_append, t_len, List.length_map]; omega
          rw [show d.val = e.val+1 by omega, at_, Slice.from_val, wrote _ _ _ (by rw [body, Slice.from_val] at in_; omega)]
          rw [build, added, ite_eq_left yes, List.map_append, ← holds, ← n_]
          simp
      · next no =>
        have none_ := (grows s it.start.val).2 fun h => no (own.mpr h)
        rw [none_]
        exact .ret ⟨len, sum, holds⟩
    rintro ⟨room1, used1⟩ ⟨len1, sum1, holds1⟩
    dsimp only at len1 sum1 holds1 ⊢
    refine Gives.step fun a one => Gives.step fun b two => Gives.step fun c three => Gives.step fun ⟨w, id⟩ key => Gives.step fun slot cast =>
      Gives.step fun x cast' => Gives.step fun _ write => .ret ?_
    have before := (build_mono s from_).length_le
    have a_ := plus (x := base) (y := used1) (by first | exact .inl one | exact .inr one) (by omega)
    have b_ := minus (x := a) (y := 1#usize) (by first | exact .inl two | exact .inr two) (by have := one_; omega)
    have c_ := minus (x := b) (y := n.len) (by first | exact .inl three | exact .inr three) (by have := one_; omega)
    rw [one_] at b_
    refine ⟨end'.trans end_, by dsimp only; omega, by rw [end_] at lt; dsimp only; omega, len1, by dsimp only; rw [start', sum1], by dsimp only; rw [start', holds1], ?_⟩
    dsimp only
    rw [start']
    intro i lo hi
    by_cases old : i < it.start.val
    · exact led i lo old
    have : i = it.start.val := by omega
    subst this
    refine ⟨_, slot, x, at_ok _ key, by rw [lifted cast, widen], ?_, ?_⟩
    · unfold bald_parallel_write.SharedInit.write at write
      split at write
      · assumption
      · simp at write
    · rw [lifted cast', cast64, c_, b_, a_, size]
      omega
  · rintro ⟨full, used⟩ ⟨len, sum, holds, led⟩
    dsimp only at len sum holds led ⊢
    refine Gives.step fun _ all => .ret ⟨?_, led⟩
    unfold massert at all
    split at all
    case isFalse => simp at all
    next e =>
    rw [← holds]
    congr 1
    have := congrArg UScalar.val e
    rw [List.take_of_length_le (by simp at this ⊢; omega)]

#print axioms size_ok
#print axioms place_ok
end StringTailPlace
