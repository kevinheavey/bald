import LayoutBinMergeEqual
import MergeClasses

/-! Which merged sections are equal as a whole. The table that remembers the
sections compares bytes, so a wrong hash cannot make two sections equal. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_equal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_dedup (place next_range small_size)

/-- Equal keys have equal bytes, and everything else that the scan and the layout read. -/
theorem same_sound {a b : WholeKey} (h : WholeKey.same a b = ok true) :
    a.strings = b.strings ∧ a.entsize = b.entsize ∧ a.align = b.align ∧ a.name.val = b.name.val ∧ a.data.val = b.data.val := by
  unfold WholeKey.same at h
  split at h
  swap
  · simp at h
  split at h
  swap
  · simp at h
  split at h
  swap
  · simp at h
  split at h
  swap
  · simp at h
  rename_i one two three
  simp only [same_bytes,bind_ok] at h
  split at h
  swap
  · simp at h
  rename_i called
  rw [core.slice.cmp.PartialEqSlice.eq_u8] at h
  have data : a.data.val.map UScalar.val = b.data.val.map UScalar.val := by simpa using h
  exact ⟨one,two,three,by simpa using called,List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) data⟩

abbrev Id := bald_layout_bin_merge_core.MergeInputId

theorem index_ (id : Id) : Gives (bald_layout_bin_merge_core.MergeInputId.index id) fun i => i.val = place id :=
  (bald_layout_bin_merge_dedup.index_place id).gives'

theorem made_ (i : Std.Usize) : Gives (bald_layout_bin_merge_core.MergeInputId.from_usize_unchecked i) fun id => place id = i.val ∧ i.val < 2^32 - 1 := by
  intro id ran
  suffices small : i.val < 2^32 - 1 from ⟨(bald_layout_bin_merge_dedup.made_place i small).gives' id ran,small⟩
  unfold bald_layout_bin_merge_core.MergeInputId.from_usize_unchecked at ran
  simp only [lift,bind_ok] at ran
  obtain ⟨_,small,_⟩ := bound ran
  unfold massert at small
  split at small
  · rename_i lt
    have lt := (UScalar.lt_equiv ..).mp lt
    rw [small_size] at lt
    exact lt
  · simp at small

/-- The table answers with an earlier section that is `Same`, or remembers this one.
`Holds t log` says that it only knows the sections and scans in `log`. -/
def Honest {T : Type} (inst : SeenSections T) (Same : Nat → Nat → Prop) (Holds : T → List (Nat × Nat) → Prop) : Prop :=
  ∀ t log input fresh, Holds t log → Gives (inst.find t input fresh) fun r =>
    (place r.1.1 = place input ∧ r.1.2 = fresh ∧ Holds r.2 ((place input,fresh.val) :: log)) ∨
      (∃ e ∈ log, place r.1.1 = e.1 ∧ r.1.2.val = e.2 ∧ Same e.1 (place input) ∧ Holds r.2 log)

structure Grouped (Same : Nat → Nat → Prop) (k : Nat) (reps : List Id) (scans : List UniqueScanId) (unique : List Id) : Prop where
  sizes : reps.length = k ∧ scans.length = k ∧ unique.length ≤ k
  each : ∀ (i : Nat) (r : Id) (s : UniqueScanId), reps[i]? = some r → scans[i]? = some s →
    place r ≤ i ∧ (place r = i ∨ Same (place r) i) ∧ ∃ u, unique[s.val]? = some u ∧ place u = place r
  fixed : ∀ (i : Nat) (r r' : Id), reps[i]? = some r → reps[place r]? = some r' → place r' = place r

/-- What the table knows agrees with what was reported. -/
def Logged (reps unique : List Id) (log : List (Nat × Nat)) : Prop :=
  ∀ e ∈ log, (∃ r, reps[e.1]? = some r ∧ place r = e.1) ∧ ∃ u, unique[e.2]? = some u ∧ place u = e.1

theorem kept {α : Type} {l : List α} {i : Nat} {x y : α} (h : l[i]? = some x) : (l ++ [y])[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

theorem last_or {α : Type} {l : List α} {i : Nat} {x y : α} (h : (l ++ [y])[i]? = some x) : l[i]? = some x ∨ (i = l.length ∧ x = y) := by
  by_cases lt : i < l.length
  · rw [List.getElem?_append_left lt] at h; exact .inl h
  · have here := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append,List.length_cons,List.length_nil] at here
    have : i = l.length := by omega
    subst this
    simp at h
    exact .inr ⟨rfl,h.symm⟩

theorem group_equal_sound {T : Type} {inst : SeenSections T} {Same : Nat → Nat → Prop} {Holds : T → List (Nat × Nat) → Prop}
    (honest : Honest inst Same Holds) (count : Std.Usize) (seen : T) (empty : Holds seen []) :
    Gives (group_equal inst count seen) fun r => Grouped Same count.val r.1.representatives.val r.1.scans.val r.1.unique.val := by
  unfold group_equal
  dsimp only
  refine Gives.step fun out ran => Gives.ret ?_
  unfold group_equal_loop at ran
  refine Gives.loops (post := fun x => Grouped Same count.val x.2.1.val x.2.2.1.val x.2.2.2.val)
    (fun x => ∃ k log, k ≤ count.val ∧ x.1.start.val = k ∧ x.1.end.val = count.val ∧ Holds x.2.1 log ∧
      Logged x.2.2.1.val x.2.2.2.2.val log ∧ Grouped Same k x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.val) ?_
    ⟨0,[],Nat.zero_le _,rfl,rfl,empty,fun e me => (by cases me),by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],
      fun i r s at_ => by simp [alloc.vec.Vec.with_capacity] at at_,fun i r r' at_ => by simp [alloc.vec.Vec.with_capacity] at at_⟩ out ran
  rintro ⟨range,seen,reps,scans,unique⟩ ⟨k,log,within,at_,stop,holds,logged,h⟩
  dsimp only at at_ stop holds logged h
  unfold group_equal_loop.body
  dsimp only [uncurry]
  refine Gives.step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none =>
    obtain rfl : k = count.val := by have := over rfl; omega
    exact Gives.ret h
  | some index =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    refine Gives.step fun input input_ => ?_
    obtain ⟨here,small⟩ := made_ _ input input_
    rw [at_] at here small
    simp only [lift,bind_ok]
    refine Gives.step fun found found_ => ?_
    have found_ := honest seen log input _ holds found found_
    obtain ⟨⟨rep,scan⟩,seen1⟩ := found
    dsimp only at found_ ⊢
    refine Gives.step fun i i_ => ?_
    have i_ := index_ rep i i_
    obtain ⟨r1,r2,r3⟩ := h.sizes
    have cast : (UScalar.cast .U32 (alloc.vec.Vec.len unique) : Std.U32).val = unique.val.length := by
      rw [UScalar.cast_val_eq]
      simp only [alloc.vec.Vec.len_val]
      exact Nat.mod_eq_of_lt (by show unique.val.length < 2^32; omega)
    have finish (unique1 : alloc.vec.Vec Id) (log1 : List (Nat × Nat)) (holds1 : Holds seen1 log1) (few : unique1.val.length ≤ k + 1)
        (grows : ∀ (a : Nat) (u : Id), unique.val[a]? = some u → unique1.val[a]? = some u)
        (low : place rep ≤ k) (like : place rep = k ∨ Same (place rep) k)
        (slot : ∃ u, unique1.val[scan.val]? = some u ∧ place u = place rep)
        (old : place rep < k → ∃ r, reps.val[place rep]? = some r ∧ place r = place rep)
        (more : ∀ reps1 : List Id, reps1 = reps.val ++ [rep] → Logged reps1 unique1.val log1) :
        ∀ reps1 scans1, alloc.vec.Vec.push reps rep = ok reps1 → alloc.vec.Vec.push scans scan = ok scans1 →
          ∃ k log, k ≤ count.val ∧ range1.start.val = k ∧ range1.end.val = count.val ∧ Holds seen1 log ∧
            Logged reps1.val unique1.val log ∧ Grouped Same k reps1.val scans1.val unique1.val := by
      intro reps1 scans1 a b
      refine ⟨k+1,log1,by omega,by omega,by rw [same]; exact stop,holds1,?_,?_⟩
      · exact more _ (pushed reps1 a)
      have a := pushed reps1 a
      have b := pushed scans1 b
      rw [a,b]
      refine ⟨⟨by simp [r1],by simp [r2],few⟩,fun j r s one two => ?_,fun j r r' one two => ?_⟩
      · rcases last_or one with one | ⟨rfl,rfl⟩
        · rcases last_or two with two | ⟨eq,_⟩
          · obtain ⟨p,q,u,v,w⟩ := h.each j r s one two
            exact ⟨p,q,u,grows _ _ v,w⟩
          · have := (List.getElem?_eq_some_iff.mp one).1; omega
        · rcases last_or two with two | ⟨_,rfl⟩
          · have := (List.getElem?_eq_some_iff.mp two).1; omega
          · rw [r1]; exact ⟨low,like,slot⟩
      · rcases last_or one with now | ⟨rfl,rfl⟩
        · have lt' := (List.getElem?_eq_some_iff.mp now).1
          have there : scans.val[j]? = some (scans.val[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
          have near := (h.each j r _ now there).1
          rcases last_or two with then_ | ⟨eq,_⟩
          · exact h.fixed j r r' now then_
          · omega
        · rcases last_or two with then_ | ⟨_,same_⟩
          · have lt' := (List.getElem?_eq_some_iff.mp then_).1
            obtain ⟨r2,at2,eq2⟩ := old (by omega)
            rw [then_] at at2; cases at2; exact eq2
          · rw [same_]
    rcases found_ with ⟨own,fresh,holds1⟩ | ⟨e,me,own,number,like,holds1⟩
    · have mine : i = range.start := (UScalar.eq_equiv ..).mpr (by rw [i_,own,here,at_])
      rw [ite_eq_left mine]
      refine Gives.step fun unique1 put_ => ?_
      have put_ := pushed unique1 put_
      have slot : unique1.val[scan.val]? = some input := by rw [put_,fresh,cast]; simp
      refine Gives.step fun reps1 a => Gives.step fun scans1 b => Gives.ret (finish unique1 _ holds1 (by rw [put_]; simp; omega) (fun a u at' => by rw [put_]; exact kept at') (by omega) (.inl (by omega))
        ⟨input,slot,by omega⟩ (fun lt' => by omega) (fun reps1 eq x mx => ?_) reps1 scans1 a b)
      subst eq
      rcases List.mem_cons.mp mx with rfl | mx
      · refine ⟨⟨rep,?_,own⟩,input,?_,rfl⟩
        · dsimp only; rw [here,← r1]; simp
        · dsimp only; rw [put_,cast]; simp
      · obtain ⟨⟨r,p,q⟩,u,v,w⟩ := logged x mx
        exact ⟨⟨r,kept p,q⟩,u,by rw [put_]; exact kept v,w⟩
    · obtain ⟨⟨r,p,q⟩,u,v,w⟩ := logged e me
      have low : e.1 < k := by have := (List.getElem?_eq_some_iff.mp p).1; omega
      have other : ¬i = range.start := fun eq => by rw [eq,at_] at i_; omega
      rw [ite_eq_right other]
      simp only [bind_ok]
      refine Gives.step fun reps1 a => Gives.step fun scans1 b => Gives.ret (finish unique log holds1 (by omega) (fun _ _ at' => at') (by omega) (.inr (by rw [own,← here]; exact like))
        ⟨u,by rw [number]; exact v,by omega⟩ (fun _ => ⟨r,by rw [own]; exact p,by omega⟩) (fun reps1 eq x mx => ?_) reps1 scans1 a b)
      subst eq
      obtain ⟨⟨r,p,q⟩,rest⟩ := logged x mx
      exact ⟨⟨r,kept p,q⟩,rest⟩

#print axioms same_sound
#print axioms group_equal_sound
end bald_layout_bin_merge_equal
