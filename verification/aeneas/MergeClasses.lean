import MergeProbe

/-! Merged sections with equal bytes share one table. When the garbage collector
drops some of them, the first one left stands for the others. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core
variable {σ : Type} [Foreign σ]

/-- The input that an ID names. -/
def place (id : MergeInputId) : Nat := id.inner.val.val - 1

theorem index_place (id : MergeInputId) : Ends (MergeInputId.index id) fun i => i.val = place id := by
  unfold MergeInputId.index
  have some_ := id.inner.property
  obtain ⟨z,run,wraps,sub⟩ := Straight.minus32 id.inner.val 1#u32 (by scalar_tac)
  simp only [core.num.nonzero.NonZero.get,lift,bind_ok,run,wraps]
  refine Ends.ret ?_
  rw [small_size,sub]
  rfl

theorem made_place (i : Std.Usize) (small : i.val < 2^32 - 1) : Ends (MergeInputId.from_usize_unchecked i) fun id => place id = i.val := by
  unfold MergeInputId.from_usize_unchecked
  simp only [lift,bind_ok]
  refine Returns.step ⟨_,Straight.holds _ ((UScalar.lt_equiv ..).mpr (by rw [small_size]; exact small))⟩ fun _ _ => ?_
  have cast : (UScalar.cast .U32 i : Std.U32).val = i.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by show i.val < 2^32; omega)
  obtain ⟨z,run,wraps,sum⟩ := Straight.plus32 (UScalar.cast .U32 i) 1#u32 (by rw [cast]; scalar_tac)
  simp only [run,wraps,bind_ok,core.num.nonzero.NonZero.new]
  rw [cast] at sum
  have some_ : z.val ≠ 0 := by rw [sum]; exact Nat.succ_ne_zero _
  simp only [some_,_root_.dite_false,Option.map_some,core.option.Option.unwrap,ofOption,bind_ok]
  refine Ends.ret ?_
  show z.val - 1 = i.val
  rw [sum]
  rfl

/-- Each kept input has the first kept one of its class. -/
structure Firsts (classes : List MergeInputId) (keep : List Std.Usize) (upto : Nat) (kept : List MergeInputId) : Prop where
  size : kept.length = upto
  each : ∀ (k : Nat) (old : Std.Usize) (c id : MergeInputId), keep[k]? = some old → classes[old.val]? = some c → kept[k]? = some id →
    place id ≤ k ∧ (∃ old' c', keep[place id]? = some old' ∧ classes[old'.val]? = some c' ∧ place c' = place c) ∧
      ∀ j < place id, ∀ (old' : Std.Usize) (c' : MergeInputId), keep[j]? = some old' → classes[old'.val]? = some c' → place c' ≠ place c

/-- What the search knows about the classes of the first k kept inputs. -/
def Knows (classes : List MergeInputId) (keep : List Std.Usize) (k : Nat) (first : List (Option MergeInputId)) : Prop :=
  first.length = classes.length ∧ ∀ (u : Nat) (e : Option MergeInputId), first[u]? = some e →
    let member (j : Nat) := ∃ (old : Std.Usize) (c : MergeInputId), keep[j]? = some old ∧ classes[old.val]? = some c ∧ place c = u
    match e with
    | none => ∀ j < k, ¬member j
    | some id => place id < k ∧ member (place id) ∧ ∀ j < place id, ¬member j

theorem first_kept_sound (classes : Slice MergeInputId) (keep : Slice Std.Usize) (few : keep.val.length < 2^32 - 1)
    (inside : ∀ old ∈ keep.val, old.val < classes.val.length) (named : ∀ c ∈ classes.val, place c < classes.val.length) :
    Ends (first_kept classes keep) fun kept => Firsts classes.val keep.val keep.val.length kept.val := by
  unfold first_kept
  refine Returns.step ?_ fun first made => ?_
  · obtain ⟨v,run,_⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneOption
      MergeInputId.Insts.CoreCloneClone) none (Slice.len classes) rfl)
    exact ⟨v,run⟩
  have filled : first.val = List.replicate classes.val.length none := by
    obtain ⟨v,run,all,_⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneOption
      MergeInputId.Insts.CoreCloneClone) none (Slice.len classes) rfl)
    rw [made] at run
    have : first = v := by simpa using run
    rw [this,all]
    simp
  unfold first_kept_loop
  refine Ends.loops (fun x => ∃ k, k ≤ keep.val.length ∧ x.1.start.val = k ∧ x.1.end.val = keep.val.length ∧
      Knows classes.val keep.val k x.2.1.val ∧ Firsts classes.val keep.val k x.2.2.val) (fun x => keep.val.length - x.1.start.val) ?_
    ⟨0,Nat.zero_le _,rfl,by simp,⟨by rw [filled]; simp,fun u e at_ => ?_⟩,rfl,fun k _ _ _ _ _ at_ => by
      simp [alloc.vec.Vec.with_capacity] at at_⟩
  swap
  · dsimp only at at_
    rw [filled] at at_
    cases (List.mem_replicate.mp (List.mem_of_getElem? at_)).2
    exact fun j lt => absurd lt (Nat.not_lt_zero _)
  rintro ⟨range,first,kept⟩ ⟨k,within,at_,stop,⟨len,knows⟩,size,each⟩
  dsimp only at at_ stop len knows size each
  unfold first_kept_loop.body
  dsimp only [uncurry]
  refine (range_returns _).step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none =>
    obtain rfl : k = keep.val.length := by have := over rfl; omega
    exact Ends.ret ⟨size,each⟩
  | some new =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    refine (read_slice (by omega)).step fun old old_ => ?_
    have old_ := at_slice old old_
    refine (read_slice (inside old (List.mem_of_getElem? old_))).step fun c c_ => ?_
    have c_ := at_slice c c_
    refine Ends.step (index_place c) fun u u_ => ?_
    have low := named c (List.mem_of_getElem? c_)
    refine (got_returns (by rw [len]; omega)).step fun e e_ => ?_
    have e_ := got e e_
    rw [at_] at old_
    have now := knows u.val e e_
    refine Returns.step ?_ fun id id_ => ?_
    · cases e with
      | none => exact Returns.of (made_place range.start (by omega))
      | some id => exact ⟨id,rfl⟩
    have found : (place id = k ∧ e = none) ∨ e = some id := by
      cases e with
      | none => exact .inl ⟨((made_place _ (by omega)).gives' id id_).trans at_,rfl⟩
      | some id1 => exact .inr (by have : id1 = id := by simpa using id_
                                   rw [this])
    have mine : ∃ (old : Std.Usize) (c' : MergeInputId), keep.val[k]? = some old ∧ classes.val[old.val]? = some c' ∧ place c' = u.val :=
      ⟨old,c,old_,c_,u_.symm⟩
    have good : place id < k + 1 ∧ (∃ (old : Std.Usize) (c' : MergeInputId), keep.val[place id]? = some old ∧ classes.val[old.val]? = some c' ∧ place c' = u.val) ∧
        ∀ j < place id, ¬∃ (old : Std.Usize) (c' : MergeInputId), keep.val[j]? = some old ∧ classes.val[old.val]? = some c' ∧ place c' = u.val := by
      rcases found with ⟨eq,rfl⟩ | rfl
      · rw [eq]
        exact ⟨Nat.lt_succ_self _,mine,now⟩
      · exact ⟨by have := now.1; omega,now.2⟩
    refine (got_mut_returns (by rw [len]; omega)).step fun r r_ => (push_returns (by scalar_tac)).step fun kept1 kept_ =>
      Ends.ret ⟨⟨k+1,by omega,by dsimp only; omega,by dsimp only; rw [same]; exact stop,⟨?_,?_⟩,?_,?_⟩,by dsimp only; omega⟩
    · dsimp only
      rw [(got_mut r r_).2,List.length_set]
      exact len
    · intro v f f_
      dsimp only at f_
      rw [(got_mut r r_).2,List.getElem?_set] at f_
      split at f_
      · rename_i hit
        subst hit
        split at f_
        · cases f_
          exact good
        · cases f_
      · rename_i miss
        have before := knows v f f_
        have other : ¬∃ (old : Std.Usize) (c' : MergeInputId), keep.val[k]? = some old ∧ classes.val[old.val]? = some c' ∧ place c' = v := by
          rintro ⟨old',c',a,b,eq⟩
          rw [old_] at a
          cases a
          rw [c_] at b
          cases b
          omega
        cases f with
        | none =>
          intro _ j lt
          rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
          · exact before j lt
          · exact other
        | some id' => exact ⟨by have := before.1; omega,before.2⟩
    · dsimp only
      rw [pushed kept1 kept_,List.length_append,size]
      rfl
    · intro j old' c' id' oldj cj idj
      dsimp only at idj
      rw [pushed kept1 kept_] at idj
      by_cases lt' : j < k
      · rw [List.getElem?_append_left (by omega)] at idj
        exact each j old' c' id' oldj cj idj
      · have : j = k := by
          have := (List.getElem?_eq_some_iff.mp idj).1
          simp only [List.length_append,List.length_cons,List.length_nil] at this
          omega
        subst this
        rw [List.getElem?_append_right (by omega),size,Nat.sub_self] at idj
        cases idj
        rw [old_] at oldj
        cases oldj
        rw [c_] at cj
        cases cj
        rw [← u_]
        exact ⟨by omega,good.2.1,fun i lt o' c' a b eq => good.2.2 i lt ⟨o',c',a,b,eq⟩⟩

/-- So the first one stands for itself, which `number_tables_sound` needs. -/
theorem firsts_fixed {classes : List MergeInputId} {keep : List Std.Usize} {kept : List MergeInputId}
    (h : Firsts classes keep keep.length kept) (k : Nat) (old : Std.Usize) (c id : MergeInputId) (a : keep[k]? = some old)
    (b : classes[old.val]? = some c) (at_ : kept[k]? = some id) (id' : MergeInputId) (at' : kept[place id]? = some id') : place id' = place id := by
  obtain ⟨le,⟨old1,c1,a1,b1,same⟩,least⟩ := h.each k old c id a b at_
  obtain ⟨le',⟨old2,c2,a2,b2,same'⟩,_⟩ := h.each (place id) old1 c1 id' a1 b1 at'
  by_contra ne
  exact least (place id') (by omega) old2 c2 a2 b2 (same'.trans same)

/-- Each input has the table of its representative, and each table has one owner. -/
structure Numbered (reps : List MergeInputId) (k : Nat) (tables : List FragTableId) (owners : List MergeInputId) : Prop where
  size : tables.length = k
  few : owners.length ≤ k
  each : ∀ (i : Nat) (r : MergeInputId) (x : FragTableId), reps[i]? = some r → tables[i]? = some x → ∃ o, owners[x.val]? = some o ∧ place o = place r
  apart : ∀ (x y : Nat) (o p : MergeInputId), owners[x]? = some o → owners[y]? = some p → place o = place p → x = y
  /-- An owner represents itself. -/
  below : ∀ o ∈ owners, place o < k ∧ reps[place o]? = some o

theorem number_tables_sound (reps : Slice MergeInputId) (small : reps.val.length < 2^32)
    (fixed : ∀ (i : Nat) (r r' : MergeInputId), reps.val[i]? = some r → reps.val[place r]? = some r' → place r' = place r)
    (back : ∀ (i : Nat) (r : MergeInputId), reps.val[i]? = some r → place r ≤ i) :
    Ends (number_tables reps) fun x => Numbered reps.val reps.val.length x.1.val x.2.val := by
  unfold number_tables
  dsimp only
  unfold number_tables_loop
  refine Ends.loops (fun x => ∃ k, k ≤ reps.val.length ∧ x.1.start.val = k ∧ x.1.end.val = reps.val.length ∧
      Numbered reps.val k x.2.1.val x.2.2.val) (fun x => reps.val.length - x.1.start.val) ?_
    ⟨0,Nat.zero_le _,rfl,by simp,rfl,by simp [alloc.vec.Vec.new],fun _ _ _ _ at_ => by simp [alloc.vec.Vec.with_capacity] at at_,
      fun _ _ _ _ at_ => by simp [alloc.vec.Vec.new] at at_,fun _ m => by simp [alloc.vec.Vec.new] at m⟩
  rintro ⟨range,tables,owners⟩ ⟨k,within,at_,stop,h⟩
  dsimp only at at_ stop h
  unfold number_tables_loop.body
  dsimp only [uncurry]
  refine (range_returns _).step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none =>
    obtain rfl : k = reps.val.length := by have := over rfl; omega
    exact Ends.ret h
  | some input =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    refine (read_slice (by omega)).step fun r r_ => Ends.step (index_place r) fun i i_ => ?_
    have r_ := at_slice r r_
    rw [at_] at r_
    have before := back k r r_
    have most := reps.property
    -- The table and the owners after this input.
    have pick : Ends (if i = range.start then do
        let owners2 ← alloc.vec.Vec.push owners r
        ok (owners2,(UScalar.cast .U32 (alloc.vec.Vec.len owners) : Std.U32))
      else do
        let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice FragTableId) tables i
        ok (owners,t)) fun y => y.1.val.length ≤ k + 1 ∧ owners.val <+: y.1.val ∧ (∃ o, y.1.val[y.2.val]? = some o ∧ place o = place r) ∧
          (∀ (x z : Nat) (o p : MergeInputId), y.1.val[x]? = some o → y.1.val[z]? = some p → place o = place p → x = z) ∧
          ∀ o ∈ y.1.val, place o < k + 1 ∧ reps.val[place o]? = some o := by
      split
      · rename_i mine
        have mine : place r = k := by rw [← i_,mine,at_]
        have few := h.few
        refine (push_returns (by omega)).step fun w put_ => Ends.ret ?_
        have put_ := pushed w put_
        have cast : (UScalar.cast .U32 (alloc.vec.Vec.len owners) : Std.U32).val = owners.val.length := by
          rw [UScalar.cast_val_eq]
          simp only [alloc.vec.Vec.len_val]
          exact Nat.mod_eq_of_lt (by show owners.val.length < 2^32; omega)
        dsimp only
        rw [put_,cast]
        refine ⟨by simp; omega,List.prefix_append _ _,⟨r,by simp,rfl⟩,fun x z o p a b eq => ?_,fun o mo => ?_⟩
        · rw [List.getElem?_append] at a b
          split at a <;> split at b
          · exact h.apart x z o p a b eq
          · have := (h.below o (List.mem_of_getElem? a)).1
            have : p = r := by have := List.mem_of_getElem? b; simpa using this
            subst this
            omega
          · have := (h.below p (List.mem_of_getElem? b)).1
            have : o = r := by have := List.mem_of_getElem? a; simpa using this
            subst this
            omega
          · have := (List.getElem?_eq_some_iff.mp a).1
            have := (List.getElem?_eq_some_iff.mp b).1
            simp only [List.length_cons,List.length_nil] at *
            omega
        · rcases List.mem_append.mp mo with mo | mo
          · have := h.below o mo; exact ⟨by omega,this.2⟩
          · rw [List.mem_singleton.mp mo,mine]; exact ⟨by omega,r_⟩
      · rename_i other
        have other : i.val ≠ range.start.val := fun h => other (UScalar.eq_of_val_eq h)
        refine (got_returns (by rw [h.size]; omega)).step fun t t_ => Ends.ret ?_
        have t_ := got t t_
        rw [i_] at t_
        have low : place r < k := by rw [← h.size]; exact (List.getElem?_eq_some_iff.mp t_).1
        have there : reps.val[place r]? = some (reps.val[place r]'(by omega)) := List.getElem?_eq_getElem (by omega)
        obtain ⟨o,own,eq⟩ := h.each _ _ t there t_
        exact ⟨by have := h.few; dsimp only; omega,List.prefix_refl _,⟨o,own,eq.trans (fixed k r _ r_ there)⟩,h.apart,
          fun o mo => by have := h.below o mo; exact ⟨by omega,this.2⟩⟩
    refine Ends.step (mid := fun y => y.1.val.length ≤ k + 1 ∧ owners.val <+: y.1.val ∧ (∃ o, y.1.val[y.2.val]? = some o ∧ place o = place r) ∧
          (∀ (x z : Nat) (o p : MergeInputId), y.1.val[x]? = some o → y.1.val[z]? = some p → place o = place p → x = z) ∧
          ∀ o ∈ y.1.val, place o < k + 1 ∧ reps.val[place o]? = some o) (by simpa [lift] using pick) fun y ⟨few,grows,⟨o,own,eq⟩,apart,below⟩ => ?_
    obtain ⟨owners1,t⟩ := y
    dsimp only at few grows own apart below ⊢
    refine (push_returns (by rw [h.size]; omega)).step fun tables1 put_ =>
      Ends.ret ⟨⟨k+1,by omega,by dsimp only; omega,by dsimp only; rw [same]; exact stop,?_⟩,by dsimp only; omega⟩
    have put_ := pushed tables1 put_
    dsimp only
    refine ⟨by rw [put_,List.length_append,h.size]; rfl,few,fun j r' x a b => ?_,apart,below⟩
    rw [put_] at b
    by_cases lt' : j < k
    · rw [List.getElem?_append_left (by rw [h.size]; exact lt')] at b
      obtain ⟨p,own',eq'⟩ := h.each j r' x a b
      obtain ⟨tail,grown⟩ := grows
      exact ⟨p,by rw [← grown,List.getElem?_append_left (List.getElem?_eq_some_iff.mp own').1]; exact own',eq'⟩
    · have : j = k := by
        have := (List.getElem?_eq_some_iff.mp b).1
        simp only [List.length_append,List.length_cons,List.length_nil,h.size] at this
        omega
      subst this
      rw [List.getElem?_append_right (by rw [h.size]),h.size,Nat.sub_self] at b
      cases b
      rw [r_] at a
      cases a
      exact ⟨o,own,eq⟩

/-- Two inputs share a table exactly if they have one representative. -/
theorem numbered_shared {reps : List MergeInputId} {k : Nat} {tables : List FragTableId} {owners : List MergeInputId}
    (h : Numbered reps k tables owners) {i j : Nat} {r q : MergeInputId} {x y : FragTableId} (a : reps[i]? = some r) (b : reps[j]? = some q)
    (c : tables[i]? = some x) (d : tables[j]? = some y) : x.val = y.val ↔ place r = place q := by
  obtain ⟨o,own,eq⟩ := h.each i r x a c
  obtain ⟨p,own',eq'⟩ := h.each j q y b d
  constructor
  · intro same
    rw [same,own'] at own
    cases own
    exact eq.symm.trans eq'
  · intro same
    exact h.apart _ _ o p own own' (by omega)

#print axioms first_kept_sound
#print axioms firsts_fixed
#print axioms number_tables_sound
#print axioms numbered_shared
end bald_layout_bin_merge_dedup
