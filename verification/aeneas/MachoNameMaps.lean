import MachoNameMap
import Straight

/-! `NameMap` is a map from names. It keeps its entries in a row and, for each name, one more than the place of its entry, or zero. -/
open Aeneas Aeneas.Std Result bald_macho_name_map
open bald_macho_names (NameId)
namespace MachoNameMaps
set_option linter.unusedSimpArgs false

variable {V : Type}

/-- Each name leads to its entry, and each entry is where its name leads. -/
structure Fits (m : NameMap V) : Prop where
  there : ∀ (n : Std.U32) s, m.slots.val[n.val]? = some s → s.val ≠ 0 → ∃ v, m.entries.val[s.val-1]? = some (n,v)
  back : ∀ i n v, m.entries.val[i]? = some (n,v) → ∃ s, m.slots.val[n.val]? = some s ∧ s.val = i+1

/-- `m` has `v` for `n`. -/
def Has (m : NameMap V) (n : NameId) (v : V) : Prop := (n,v) ∈ m.entries.val

theorem index_is (n : NameId) : NameId.index n = ok (UScalar.cast .Usize n) := rfl

theorem cast_val (n : Std.U32) : (UScalar.cast .Usize n).val = n.val := by simp

theorem get_at {T : Type} (v : Slice T) (i : Std.Usize) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val]? := by
  rfl

theorem deref_is {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

theorem at_is {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨_,run,rfl⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v i lt)
  rw [alloc.vec.Vec.index_slice_index]; exact run

theorem mut_is {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (x,v.set i) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v i lt)
  rw [alloc.vec.Vec.index_mut_slice_index]; exact run

/-- What `find` finds: the place of a name's entry. -/
theorem find_is {m : NameMap V} (fits : Fits m) (n : NameId) :
    (NameMap.find m n = ok none ∧ ∀ (i : Nat) (v : V), m.entries.val[i]? ≠ some (n,v)) ∨ ∃ (i : Std.Usize) (v : V), NameMap.find m n = ok (some i) ∧ m.entries.val[i.val]? = some (n,v) := by
  unfold NameMap.find
  simp only [index_is,get_at,deref_is,cast_val,bind_ok,bind_tc_ok]
  cases h : m.slots.val[n.val]? with
  | none =>
    refine .inl ⟨rfl,fun i v hi => ?_⟩
    obtain ⟨s,hs,_⟩ := fits.back i n v hi
    rw [h] at hs; cases hs
  | some s =>
    by_cases z : s = 0#u32
    · subst z
      refine .inl ⟨rfl,fun i v hi => ?_⟩
      obtain ⟨s,hs,e⟩ := fits.back i n v hi
      rw [h] at hs; cases hs; simp at e
    · have nz : s.val ≠ 0 := fun e => z (by scalar_tac)
      obtain ⟨v,hv⟩ := fits.there n s h nz
      obtain ⟨i,sub,sub',iv⟩ := Straight.minusSize (UScalar.cast .Usize s) 1#usize (by rw [cast_val]; scalar_tac)
      have iv : i.val = s.val-1 := by rw [cast_val] at iv; exact iv
      refine .inr ⟨i,v,?_,by rw [iv]; exact hv⟩
      split
      · rename_i e; cases e
      · rename_i e; cases e
        split
        · exact absurd rfl z
        · simp only [lift,sub,sub',bind_ok,bind_tc_ok]

/-- No name has two values. -/
theorem one {m : NameMap V} (fits : Fits m) {n : NameId} {i j : Nat} {v w : V} (h : m.entries.val[i]? = some (n,v)) (k : m.entries.val[j]? = some (n,w)) : i = j := by
  obtain ⟨s,hs,e⟩ := fits.back i n v h
  obtain ⟨t,ht,f⟩ := fits.back j n w k
  rw [hs] at ht; cases ht; omega

theorem has_iff {m : NameMap V} {n : NameId} {v : V} : Has m n v ↔ ∃ i : Nat, m.entries.val[i]? = some (n,v) := List.mem_iff_getElem?

/-- **The value of a name.** -/
theorem get_is {m : NameMap V} (fits : Fits m) (n : NameId) : ∃ o, NameMap.get m n = ok o ∧ ∀ v, o = some v ↔ Has m n v := by
  unfold NameMap.get
  rcases find_is fits n with ⟨run,none_⟩ | ⟨i,v,run,at_⟩
  · refine ⟨none,by simp only [run,bind_ok,bind_tc_ok,core.option.Try.branch]; rfl,fun v => ?_⟩
    rw [has_iff]; exact ⟨fun h => (by cases h),fun ⟨i,h⟩ => absurd h (none_ i v)⟩
  · refine ⟨some v,?_,fun w => ?_⟩
    · simp only [run,bind_ok,bind_tc_ok,core.option.Try.branch,at_is _ i at_,uncurry]
    · rw [has_iff]
      constructor
      · intro h; cases h; exact ⟨_,at_⟩
      · rintro ⟨j,h⟩; cases one fits at_ h; rw [at_] at h; cases h; rfl

theorem contains_is {m : NameMap V} (fits : Fits m) (n : NameId) : ∃ b, NameMap.contains_key m n = ok b ∧ (b = true ↔ ∃ v, Has m n v) := by
  unfold NameMap.contains_key
  simp only [index_is,get_at,deref_is,cast_val,bind_ok,bind_tc_ok]
  cases h : m.slots.val[n.val]? with
  | none =>
    refine ⟨false,rfl,by simp,fun ⟨v,hv⟩ => ?_⟩
    obtain ⟨i,hi⟩ := has_iff.mp hv
    obtain ⟨s,hs,_⟩ := fits.back i n v hi
    rw [h] at hs; cases hs
  | some s =>
    refine ⟨s != 0#u32,rfl,fun nz => ?_,fun ⟨v,hv⟩ => ?_⟩
    · obtain ⟨v,hv⟩ := fits.there n s h (by simp at nz; scalar_tac)
      exact ⟨v,has_iff.mpr ⟨_,hv⟩⟩
    · obtain ⟨i,hi⟩ := has_iff.mp hv
      obtain ⟨s,hs,e⟩ := fits.back i n v hi
      rw [h] at hs; cases hs
      simp only [bne_iff_ne,ne_eq]; rintro rfl; simp at e

/-- There is room for a name: its number and those of the entries fit. -/
def Room (m : NameMap V) (n : NameId) : Prop := n.val < 2^31 ∧ m.entries.val.length + 1 < 2^32

theorem power (n : Nat) (h : n < 2^31) : n+1 ≤ UScalar.ceilPow2 (n+1) ∧ UScalar.ceilPow2 (n+1) ≤ 2^31 := by
  unfold UScalar.ceilPow2
  split
  · omega
  · rename_i big
    have : n+1-1 = n := rfl
    rw [this]
    have nz : n ≠ 0 := by omega
    exact ⟨Nat.lt_log2_self,Nat.pow_le_pow_right (by decide) ((Nat.log2_lt nz).mpr h)⟩

theorem wide : 2^32 ≤ Std.Usize.max + 1 := by scalar_tac

/-- The slots after room is made for a name. -/
theorem grown (slots : alloc.vec.Vec Std.U32) (n : NameId) (h : n.val < 2^31) (more : UScalar.cast .Usize n >= alloc.vec.Vec.len slots) :
    ∃ (i j : Std.Usize) (s : alloc.vec.Vec Std.U32), UScalar.cast .Usize n + 1#usize = ok i ∧ Std.Usize.wrapping_add (UScalar.cast .Usize n) 1#usize = i ∧
      core.num.Usize.next_power_of_two i = ok j ∧ alloc.vec.Vec.resize core.clone.CloneU32 slots j 0#u32 = ok s ∧ n.val < s.val.length ∧
      (∀ (k : Nat) x, slots.val[k]? = some x → s.val[k]? = some x) ∧ ∀ (k : Nat) x, s.val[k]? = some x → slots.val[k]? = some x ∨ x = 0#u32 := by
  have w := wide
  have len : (alloc.vec.Vec.len slots).val = slots.val.length := by simp
  have more : slots.val.length ≤ n.val := by have : (alloc.vec.Vec.len slots).val ≤ (UScalar.cast .Usize n).val := more; rw [len,cast_val] at this; exact this
  obtain ⟨lo,hi⟩ := power n.val h
  obtain ⟨i,add,add',iv⟩ := Straight.plusSize (UScalar.cast .Usize n) 1#usize (by rw [cast_val]; scalar_tac)
  have iv : i.val = n.val+1 := by rw [cast_val] at iv; exact iv
  obtain ⟨j,pow,jv⟩ := Straight.result (UScalar.next_power_of_two.spec i (by rw [iv]; have : 2 ^ UScalarTy.Usize.numBits = Std.Usize.max + 1 := by scalar_tac
                                                                             omega))
  have jv : j.val = UScalar.ceilPow2 (n.val+1) := by rw [jv,iv]
  obtain ⟨s,size,sv⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU32 slots j 0#u32 rfl)
  have sv : s.val = slots.val ++ List.replicate (j.val-slots.val.length) 0#u32 := by
    rw [sv,List.resize]; simp only [Nat.zero_le,ge_iff_le,ite_true]; rw [List.take_of_length_le (by omega)]
  refine ⟨i,j,s,add,add',pow,size,?_,fun k x e => ?_,fun k x e => ?_⟩
  · rw [sv,List.length_append,List.length_replicate]; omega
  · rw [sv,List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e
  · rw [sv,List.getElem?_append] at e
    split at e
    · exact .inl e
    · rw [List.getElem?_replicate] at e; split at e <;> cases e; exact .inr rfl

theorem add_is {m : NameMap V} (n : NameId) (v : V) (room : Room m n) :
    ∃ (m' : NameMap V) (back : V → VacantEntry V) (s : List Std.U32), VacantEntry.insert ⟨m,n⟩ v = ok (v,back) ∧ (back v).map = m' ∧ m'.entries.val = m.entries.val ++ [(n,v)] ∧
      m'.slots.val = List.set s n.val ⟨BitVec.ofNat 32 (m.entries.val.length+1)⟩ ∧ n.val < s.length ∧
      (∀ (k : Nat) x, m.slots.val[k]? = some x → s[k]? = some x) ∧ ∀ (k : Nat) x, s[k]? = some x → m.slots.val[k]? = some x ∨ x = 0#u32 := by
  have w := wide
  obtain ⟨e,push,ev⟩ := Straight.result (alloc.vec.Vec.push_spec m.entries (n,v) (by have := room.2; omega))
  have here : ∀ s : alloc.vec.Vec Std.U32, n.val < s.val.length → ∃ x, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) s (UScalar.cast .Usize n) = ok (x,s.set (UScalar.cast .Usize n)) :=
    fun s long => ⟨_,mut_is s (UScalar.cast .Usize n) (x := s.val[n.val]) (by rw [cast_val]; exact List.getElem?_eq_getElem long)⟩
  obtain ⟨back,last,whole⟩ : ∃ back, core.slice.Slice.last_mut (alloc.vec.Vec.deref_mut e).1 = ok (some (n,v),back) ∧
      ((alloc.vec.Vec.deref_mut e).2 (back (some (n,v)))).val = e.val := by
    have end_ : e.val.getLast? = some (n,v) := by rw [ev]; simp
    refine ⟨_,by unfold core.slice.Slice.last_mut; congr 2,?_⟩
    have inner : e.slice.val = m.entries.val ++ [(n,v)] := ev
    rw [ev]
    simp only [alloc.vec.Vec.deref_mut]
    change (Slice.from (e.slice.val.set (e.slice.val.length-1) (n,v)) _).val = _
    simp [inner]
  have count : (UScalar.cast .U32 (alloc.vec.Vec.len e)) = ⟨BitVec.ofNat 32 (m.entries.val.length+1)⟩ := by
    rw [UScalar.eq_equiv,UScalar.cast_val_eq]
    have : (alloc.vec.Vec.len e).val = m.entries.val.length+1 := by simp [ev]
    rw [this]; simp [UScalar.val]
  unfold VacantEntry.insert
  simp only [index_is,bind_ok,bind_tc_ok]
  by_cases more : UScalar.cast .Usize n >= alloc.vec.Vec.len m.slots
  · obtain ⟨i,j,s,add,add',pow,size,long,old,new⟩ := grown m.slots n room.1 more
    obtain ⟨x,slot⟩ := here s long
    simp only [more,ite_true,add,add',pow,size,push,slot,last,lift,core.option.Option.expect_mut,core.option.Option.unwrap_mut,bind_ok,bind_tc_ok,uncurry]
    refine ⟨_,_,s.val,rfl,rfl,?_,?_,long,old,new⟩
    · exact whole.trans ev
    · simp only [count]; simp
  · have long : n.val < m.slots.val.length := by
      have : ¬(alloc.vec.Vec.len m.slots).val ≤ (UScalar.cast .Usize n).val := more
      rw [cast_val] at this; simpa using this
    obtain ⟨x,slot⟩ := here m.slots long
    simp only [more,ite_false,push,slot,last,lift,core.option.Option.expect_mut,core.option.Option.unwrap_mut,bind_ok,bind_tc_ok,uncurry]
    refine ⟨_,_,m.slots.val,rfl,rfl,?_,?_,long,fun _ _ h => h,fun _ _ h => .inl h⟩
    · exact whole.trans ev
    · simp only [count]; simp

/-- The value of a name after a change. -/
theorem changed_fits {m m' : NameMap V} (fits : Fits m) {n : NameId} {v : V} {s : List Std.U32} (none_ : ∀ (i : Nat) (v : V), m.entries.val[i]? ≠ some (n,v)) (room : m.entries.val.length + 1 < 2^32)
    (entries : m'.entries.val = m.entries.val ++ [(n,v)]) (slots : m'.slots.val = List.set s n.val ⟨BitVec.ofNat 32 (m.entries.val.length+1)⟩) (long : n.val < s.length)
    (old : ∀ (k : Nat) x, m.slots.val[k]? = some x → s[k]? = some x) (new : ∀ (k : Nat) x, s[k]? = some x → m.slots.val[k]? = some x ∨ x = 0#u32) : Fits m' := by
  have number : (⟨BitVec.ofNat 32 (m.entries.val.length+1)⟩ : Std.U32).val = m.entries.val.length+1 := by simp [UScalar.val]; omega
  constructor
  · intro k x h nz
    rw [slots,List.getElem?_set] at h
    split at h
    · rename_i e
      have : k = n := by rw [UScalar.eq_equiv]; exact e.symm
      subst this
      cases h
      exact ⟨v,by rw [entries,number]; simp⟩
    · rcases new _ _ h with h | h
      · obtain ⟨w,hw⟩ := fits.there k x h nz
        exact ⟨w,by rw [entries,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hw).1]; exact hw⟩
      · subst h; simp at nz
  · intro i k w h
    rw [entries,List.getElem?_append] at h
    split at h
    · obtain ⟨x,hx,e⟩ := fits.back i k w h
      refine ⟨x,?_,e⟩
      rw [slots,List.getElem?_set_ne (fun e => none_ i w (by have : k = n := by { rw [UScalar.eq_equiv]; exact e.symm }
                                                             rw [← this]; exact h))]
      exact old _ _ hx
    · have : i - m.entries.val.length = 0 := by have := (List.getElem?_eq_some_iff.mp h).1; simp at this; omega
      rw [this] at h; cases h
      exact ⟨_,by rw [slots,List.getElem?_set_self long],by rw [number]; omega⟩

/-- **After `insert`, the name has the new value,** and the others have theirs. It returns the old one. -/
theorem insert_is {m : NameMap V} (fits : Fits m) (n : NameId) (v : V) (room : Room m n) :
    ∃ o m', NameMap.insert m n v = ok (o,m') ∧ Fits m' ∧ (∀ w, o = some w ↔ Has m n w) ∧ ∀ k w, Has m' k w ↔ if k = n then w = v else Has m k w := by
  unfold NameMap.insert
  rcases find_is fits n with ⟨run,none_⟩ | ⟨i,u,run,at_⟩
  · obtain ⟨m',back,s,put,is,entries,slots,long,old,new⟩ := add_is (m := m) n v room
    refine ⟨none,m',by simp only [run,put,bind_ok,bind_tc_ok,uncurry]; rw [← is],changed_fits fits none_ room.2 entries slots long old new,fun w => ?_,fun k w => ?_⟩
    · rw [has_iff]; exact ⟨fun h => (by cases h),fun ⟨i,h⟩ => absurd h (none_ i w)⟩
    · unfold Has
      rw [entries,List.mem_append,List.mem_singleton,Prod.mk.injEq]
      split
      · rename_i e; subst e
        exact ⟨fun h => h.elim (fun h => absurd (List.mem_iff_getElem?.mp h).choose_spec (none_ _ w)) (·.2),fun h => .inr ⟨rfl,h⟩⟩
      · rename_i e; simp [e]
  · refine ⟨some u,{ m with entries := m.entries.set i (n,v) },by simp only [run,mut_is _ i at_,core.mem.replace,bind_ok,bind_tc_ok,uncurry],?_,fun w => ?_,fun k w => ?_⟩
    · have lt := (List.getElem?_eq_some_iff.mp at_).1
      constructor
      · intro k x h nz
        obtain ⟨w,hw⟩ := fits.there k x h nz
        simp only [alloc.vec.Vec.set_val_eq,List.getElem?_set]
        split
        · rename_i e; rw [← e,at_] at hw; cases hw; exact ⟨v,by simp [e ▸ lt]⟩
        · exact ⟨w,hw⟩
      · intro j k w h
        simp only [alloc.vec.Vec.set_val_eq,List.getElem?_set] at h
        split at h
        · rename_i e; subst e; cases h; exact fits.back _ _ _ at_
        · exact fits.back _ _ _ h
    · rw [has_iff]
      constructor
      · intro h; cases h; exact ⟨_,at_⟩
      · rintro ⟨j,h⟩; cases one fits at_ h; rw [at_] at h; cases h; rfl
    · have lt := (List.getElem?_eq_some_iff.mp at_).1
      rw [has_iff,has_iff]
      simp only [alloc.vec.Vec.set_val_eq,List.getElem?_set]
      by_cases ne : k = n
      · subst ne
        rw [ite_eq_left rfl]
        constructor
        · rintro ⟨j,h⟩
          split at h
          · cases h; rfl
          · rename_i ne; exact absurd (one fits at_ h) ne
        · rintro rfl; exact ⟨i.val,by simp [lt]⟩
      · rw [ite_eq_right ne]
        constructor
        · rintro ⟨j,h⟩
          split at h
          · cases h; exact absurd rfl ne
          · exact ⟨j,h⟩
        · rintro ⟨j,h⟩
          refine ⟨j,?_⟩
          rw [ite_eq_right]; exact h
          rintro rfl; rw [at_] at h; cases h; exact ne rfl

/-- A row whose entry `i` made way for the last one. -/
theorem dropped {α : Type} (l : List α) (i : Nat) (x : α) (h : l[i]? = some x) (j : Nat) :
    ((l.set i (l.getLast?.getD x)).dropLast)[j]? = if j < l.length-1 then (if i = j then l[l.length-1]? else l[j]?) else none := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_dropLast,List.length_set]
  split
  · rw [List.getElem?_set]
    split
    · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega : l.length-1 < l.length)]; rfl
    · rfl
  · rfl

/-- **After `remove`, the name has no value,** and the others have theirs. It returns the old one. -/
theorem remove_is {m : NameMap V} (fits : Fits m) (small : m.entries.val.length < 2^32) (n : NameId) :
    ∃ o m', NameMap.remove m n = ok (o,m') ∧ Fits m' ∧ (∀ w, o = some w ↔ Has m n w) ∧ ∀ k w, Has m' k w ↔ k ≠ n ∧ Has m k w := by
  unfold NameMap.remove
  rcases find_is fits n with ⟨run,none_⟩ | ⟨i,u,run,at_⟩
  · refine ⟨none,m,by simp only [run,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok],fits,fun w => ?_,fun k w => ?_⟩
    · rw [has_iff]; exact ⟨fun h => (by cases h),fun ⟨i,h⟩ => absurd h (none_ i w)⟩
    · refine ⟨fun h => ⟨?_,h⟩,(·.2)⟩
      rintro rfl; obtain ⟨i,h⟩ := has_iff.mp h; exact none_ i w h
  · have lt := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨x,hx,xv⟩ := fits.back _ _ _ at_
    have w := wide
    have slot := mut_is m.slots (UScalar.cast .Usize n) (x := x) (by rw [cast_val]; exact hx)
    obtain ⟨e,swap,ev⟩ : ∃ e, alloc.vec.Vec.swap_remove alloc.alloc.Global m.entries i = ok ((n,u),e) ∧ e.val = (m.entries.val.set i.val (m.entries.val.getLast?.getD (n,u))).dropLast :=
      ⟨_,by unfold alloc.vec.Vec.swap_remove; simp only [at_]; rfl,by simp [alloc.vec.Vec.val, alloc.vec.Vec.from]⟩
    have row := fun j => (congrArg (·[j]?) ev).trans (dropped m.entries.val i.val (n,u) at_ j)
    have old : ∀ w, some u = some w ↔ Has m n w := fun w => by
      rw [has_iff]
      constructor
      · intro h; cases h; exact ⟨_,at_⟩
      · rintro ⟨j,h⟩; cases one fits at_ h; rw [at_] at h; cases h; rfl
    -- Any entry that is left was there under another name.
    have left_ : ∀ k w, (k,w) ∈ e.val ↔ k ≠ n ∧ Has m k w := fun k w => by
      unfold Has
      rw [List.mem_iff_getElem?,List.mem_iff_getElem?]
      constructor
      · rintro ⟨j,h⟩
        rw [row] at h
        split at h
        · split at h
          · exact ⟨fun c => (by subst c; have := one fits at_ h; omega),_,h⟩
          · rename_i ne; exact ⟨fun c => (by subst c; exact ne (one fits at_ h)),_,h⟩
        · cases h
      · rintro ⟨ne,j,h⟩
        have jl := (List.getElem?_eq_some_iff.mp h).1
        have ji : i.val ≠ j := fun c => by subst c; rw [at_] at h; cases h; exact ne rfl
        by_cases c : j = m.entries.val.length-1
        · exact ⟨i.val,by rw [row,ite_eq_left (by omega),ite_eq_left rfl,← c]; exact h⟩
        · exact ⟨j,by rw [row,ite_eq_left (by omega),ite_eq_right ji]; exact h⟩
    by_cases last : i.val = m.entries.val.length-1
    · have gone : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (NameId × V)) (alloc.vec.Vec.deref e) i = ok none := by
        rw [get_at,deref_is,row,ite_eq_right (by omega)]
      refine ⟨some u,{ slots := m.slots.set (UScalar.cast .Usize n) 0#u32, entries := e },
        by simp only [run,core.option.Try.branch,index_is,slot,swap,gone,bind_ok,bind_tc_ok,uncurry],⟨fun k y h nz => ?_,fun j k w h => ?_⟩,old,left_⟩
      · simp only [alloc.vec.Vec.set_val_eq,cast_val,List.getElem?_set] at h
        split at h
        · split at h <;> cases h; simp at nz
        · rename_i ne
          obtain ⟨w,hw⟩ := fits.there k y h nz
          have yl := (List.getElem?_eq_some_iff.mp hw).1
          have yi : i.val ≠ y.val-1 := fun c => by rw [← c,at_] at hw; cases hw; exact ne rfl
          exact ⟨w,by rw [row,ite_eq_left (by omega),ite_eq_right yi]; exact hw⟩
      · have ne := ((left_ k w).mp (List.mem_of_getElem? h)).1
        rw [row] at h
        split at h
        · split at h
          · omega
          · obtain ⟨y,hy,yv⟩ := fits.back _ _ _ h
            refine ⟨y,?_,yv⟩
            simp only [alloc.vec.Vec.set_val_eq,cast_val]
            rw [List.getElem?_set_ne (fun c => ne (by rw [UScalar.eq_equiv]; exact c.symm))]; exact hy
        · cases h
    · obtain ⟨⟨moved,t⟩,hm⟩ : ∃ p, m.entries.val[m.entries.val.length-1]? = some p := ⟨_,List.getElem?_eq_getElem (by omega)⟩
      have there_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (NameId × V)) (alloc.vec.Vec.deref e) i = ok (some (moved,t)) := by
        rw [get_at,deref_is,row,ite_eq_left (by omega),ite_eq_left rfl,hm]
      have mn : moved ≠ n := fun c => by subst c; have := one fits at_ hm; omega
      have mv : ¬ n.val = moved.val := fun c => mn (by rw [UScalar.eq_equiv]; exact c.symm)
      obtain ⟨y,hy,yv⟩ := fits.back _ _ _ hm
      have iv : (UScalar.cast .U32 i).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change _ < 2^32; omega)
      obtain ⟨c,add,add',cv⟩ := Straight.plus32 (UScalar.cast .U32 i) 1#u32 (by rw [iv]; scalar_tac)
      have cv : c.val = i.val+1 := by rw [cv,iv]; rfl
      have slot2 := mut_is (m.slots.set (UScalar.cast .Usize n) 0#u32) (UScalar.cast .Usize moved) (x := y) (by
        simp only [alloc.vec.Vec.set_val_eq,cast_val]; rw [List.getElem?_set_ne mv]; exact hy)
      refine ⟨some u,{ slots := (m.slots.set (UScalar.cast .Usize n) 0#u32).set (UScalar.cast .Usize moved) c, entries := e },
        by simp only [run,core.option.Try.branch,index_is,slot,swap,there_,lift,add,add',slot2,bind_ok,bind_tc_ok,uncurry],⟨fun k y h nz => ?_,fun j k w h => ?_⟩,old,left_⟩
      · simp only [alloc.vec.Vec.set_val_eq,cast_val,List.getElem?_set,List.length_set] at h
        split at h
        · rename_i e'
          have : k = moved := by rw [UScalar.eq_equiv]; exact e'.symm
          subst this
          split at h <;> cases h
          exact ⟨t,by rw [cv,row,Nat.add_sub_cancel,ite_eq_left (by omega),ite_eq_left rfl]; exact hm⟩
        · rename_i nm
          split at h
          · split at h <;> cases h; simp at nz
          · rename_i ne
            obtain ⟨w,hw⟩ := fits.there k y h nz
            have yl := (List.getElem?_eq_some_iff.mp hw).1
            have yi : i.val ≠ y.val-1 := fun c => by rw [← c,at_] at hw; cases hw; exact ne rfl
            have ye : y.val-1 ≠ m.entries.val.length-1 := fun c => by rw [c,hm] at hw; cases hw; exact nm rfl
            exact ⟨w,by rw [row,ite_eq_left (by omega),ite_eq_right yi]; exact hw⟩
      · have ne := ((left_ k w).mp (List.mem_of_getElem? h)).1
        rw [row] at h
        split at h
        · split at h
          · rename_i ij; rw [hm] at h; cases h
            refine ⟨c,?_,by rw [cv,ij]⟩
            simp only [alloc.vec.Vec.set_val_eq,cast_val]
            rw [List.getElem?_set_self]; rw [List.length_set]; exact (List.getElem?_eq_some_iff.mp hy).1
          · obtain ⟨z,hz,zv⟩ := fits.back _ _ _ h
            refine ⟨z,?_,zv⟩
            simp only [alloc.vec.Vec.set_val_eq,cast_val]
            rw [List.getElem?_set_ne,List.getElem?_set_ne (fun c => ne (by rw [UScalar.eq_equiv]; exact c.symm))]
            · exact hz
            · intro c
              have : k = moved := by rw [UScalar.eq_equiv]; exact c.symm
              subst this; have := one fits hm h; omega
        · cases h

#print axioms insert_is
#print axioms remove_is
#print axioms get_is
#print axioms contains_is
end MachoNameMaps
