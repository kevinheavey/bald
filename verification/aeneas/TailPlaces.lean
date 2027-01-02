import ShardTails

/-! `append_tails` returns. It moves the placements of the sections whose ordinary contents go behind the merged ones, and no others. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open _root_.bald_layout_bin_merge_dedup (next_range at_slice slice_mut small_size align_up_exact range_returns read_slice element_returns align_returns Returns Returns.step Returns.of)
open bald_layout_merge_types (OutputSectionId OutputSection)
open bald_layout_placement (Placement PlacementTarget)

/-- The placement is in output section `x`. -/
def InSection (p : Placement) (x : Nat) : Prop := 2 < p.out_sec.val ∧ (~~~ p.out_sec : Std.U32).val = x

/-- Only placements in sections with `P` got another offset. -/
def Shifted (P : Nat → Prop) (old new : List Placement) : Prop :=
  new.length = old.length ∧ ∀ (i : Nat) (p : Placement), old[i]? = some p → ∃ q, new[i]? = some q ∧ q.out_sec = p.out_sec ∧ ((∀ x, InSection p x → ¬P x) → q = p)

/-- The same for all files. -/
def Moves (P : Nat → Prop) (old new : List (Slice Placement)) : Prop :=
  new.length = old.length ∧ ∀ (f : Nat) (file : Slice Placement), old[f]? = some file → ∃ file', new[f]? = some file' ∧ Shifted P file.val file'.val

theorem Shifted.refl (P : Nat → Prop) (l : List Placement) : Shifted P l l := ⟨rfl,fun _ p h => ⟨p,h,rfl,fun _ => rfl⟩⟩

theorem Shifted.trans {P Q R : Nat → Prop} {a b c : List Placement} (h : Shifted P a b) (g : Shifted Q b c) (p : ∀ x, P x → R x) (q : ∀ x, Q x → R x) : Shifted R a c := by
  refine ⟨g.1.trans h.1,fun i s at_ => ?_⟩
  obtain ⟨t,ht,e1,s1⟩ := h.2 i s at_
  obtain ⟨u,hu,e2,s2⟩ := g.2 i t ht
  refine ⟨u,hu,e2.trans e1,fun free => ?_⟩
  obtain rfl := s1 fun x hx px => free x hx (p x px)
  exact s2 fun x hx qx => free x hx (q x qx)

theorem Moves.refl (P : Nat → Prop) (l : List (Slice Placement)) : Moves P l l := ⟨rfl,fun _ f h => ⟨f,h,.refl P _⟩⟩

theorem Moves.trans {P Q R : Nat → Prop} {a b c : List (Slice Placement)} (h : Moves P a b) (g : Moves Q b c) (p : ∀ x, P x → R x) (q : ∀ x, Q x → R x) : Moves R a c := by
  refine ⟨g.1.trans h.1,fun i s at_ => ?_⟩
  obtain ⟨t,ht,s1⟩ := h.2 i s at_
  obtain ⟨u,hu,s2⟩ := g.2 i t ht
  exact ⟨u,hu,s1.trans s2 p q⟩

private theorem section_of (t : PlacementTarget) (id : OutputSectionId) :
    ∃ o, PlacementTarget.output_section t = ok o ∧ core.option.PartialEqOption.eq OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId o (some id) =
      ok (decide (2 < t.val ∧ (~~~ t : Std.U32).val = id.val)) := by
  have two : (PlacementTarget.MERGE : Std.U32).val = 2 := by unfold PlacementTarget.MERGE; rfl
  unfold PlacementTarget.output_section
  dsimp only
  by_cases h : t > PlacementTarget.MERGE
  · have big : 2 < t.val := by rw [gt_iff_lt,UScalar.lt_equiv,two] at h; exact h
    refine ⟨some (~~~ t : Std.U32),by rw [ite_eq_left h]; simp [lift,OutputSectionId.from_u32],?_⟩
    simp only [core.option.PartialEqOption.eq,OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq]
    congr 1
    simp only [big,true_and,decide_eq_decide]
    exact UScalar.eq_equiv ..
  · have small : ¬2 < t.val := by rw [gt_iff_lt,UScalar.lt_equiv,two] at h; exact h
    refine ⟨none,by rw [ite_eq_right h],?_⟩
    simp [core.option.PartialEqOption.eq,small]

/-- One file. -/
theorem shift_file (id : OutputSectionId) (start : Std.U64) (file : Slice Placement)
    (room : ∀ p ∈ file.val, InSection p id.val → p.offset.val + start.val < 2^64) :
    Ends (bald_layout_section_init.append_tail_loop0_loop0 { start := 0#usize, «end» := Slice.len file } id start file) fun r => Shifted (· = id.val) file.val r.val := by
  unfold bald_layout_section_init.append_tail_loop0_loop0
  have len : (Slice.len file).val = file.val.length := by simp
  refine Ends.loops (fun x : core.ops.range.Range Std.Usize × Slice Placement => ∃ k, k ≤ file.val.length ∧ x.1.start.val = k ∧ x.1.end.val = file.val.length ∧
      Shifted (· = id.val) file.val x.2.val ∧ ∀ i, k ≤ i → x.2.val[i]? = file.val[i]?) (fun x => file.val.length - x.1.start.val) ?_
    ⟨0,Nat.zero_le _,rfl,len,.refl _ _,fun _ _ => rfl⟩
  rintro ⟨range,now⟩ ⟨k,within,at_,stop,done_,later⟩
  dsimp only at at_ stop done_ later
  unfold bald_layout_section_init.append_tail_loop0_loop0.body
  dsimp only [uncurry]
  refine (range_returns _).step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none => exact Ends.ret done_
  | some new =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    have count : now.val.length = file.val.length := done_.1
    simp only [bald_layout_placement.Placements.target,Bind.bind,Aeneas.Std.bind_assoc,bind_ok]
    refine (read_slice (by omega)).step fun p read_ => ?_
    have p_ := at_slice p read_
    obtain ⟨o,run1,run2⟩ := section_of p.out_sec id
    simp only [run1,run2,bind_ok]
    have step : range1.start.val = k+1 := by omega
    split
    · rename_i mine
      have mine := of_decide_eq_true mine
      have was : file.val[k]? = some p := by rw [← later k (Nat.le_refl _),← at_]; exact p_
      have room := room p (List.mem_of_getElem? was) mine
      obtain ⟨z,run,wraps,sum⟩ := Straight.plus64 p.offset start (by scalar_tac)
      simp only [bald_layout_placement.Placements.at,read_,run,wraps,lift,bind_ok,bald_layout_placement.Placements.set_offset,Bind.bind,Aeneas.Std.bind_assoc]
      refine (index_mut_returns (by omega)).step fun w w_ => ?_
      obtain ⟨got_,put⟩ := slice_mut w w_
      obtain ⟨p1,back⟩ := w
      dsimp only at got_ put
      rw [p_] at got_
      cases got_
      simp only [uncurry,bind_ok,bind_tc_ok]
      refine Ends.ret ⟨⟨k+1,by omega,step,by dsimp only; rw [same]; exact stop,⟨?_,fun i q hq => ?_⟩,fun i le => ?_⟩,by dsimp only; omega⟩
      · dsimp only; rw [put,List.length_set]; exact count
      · dsimp only
        rw [put,at_]
        by_cases eq : k = i
        · subst eq
          rw [was] at hq
          cases hq
          exact ⟨_,List.getElem?_set_self (by omega),rfl,fun free => absurd rfl (free _ mine)⟩
        · rw [List.getElem?_set_ne eq]; exact done_.2 i q hq
      · dsimp only
        rw [put,at_,List.getElem?_set_ne (by omega)]; exact later i (by omega)
    · exact Ends.ret ⟨⟨k+1,by omega,step,by dsimp only; rw [same]; exact stop,done_,fun i le => later i (by omega)⟩,by dsimp only; omega⟩

private theorem put_at {T : Type} (s : Slice T) (i : Nat) (x : T) : (s.setAtNat i x).val = s.val.set i x := by simp [Slice.setAtNat]

private theorem next_mut {T : Type} (it : core.slice.iter.IterMut T) : Ends (core.slice.iter.IteratorIterMut.next it) fun r =>
    (r.1 = none → it.slice.val.length ≤ it.i ∧ r.2.1 = it ∧ ∀ rest_, r.2.2 rest_ none = rest_) ∧
    ∀ x, r.1 = some x → it.slice.val[it.i]? = some x ∧ r.2.1 = { it with i := it.i + 1 } ∧ ∀ rest_ y, r.2.2 rest_ (some y) = { rest_ with slice := rest_.slice.setAtNat it.i y } := by
  unfold core.slice.iter.IteratorIterMut.next
  split
  · rename_i lt
    refine Ends.ret ?_
    refine ⟨fun no => absurd no (by simp),fun x eq => ?_⟩
    obtain rfl := Option.some.inj eq
    exact ⟨List.getElem?_eq_getElem (by simpa using lt),rfl,fun _ _ => rfl⟩
  · rename_i over
    exact Ends.ret ⟨fun _ => ⟨by simpa using over,rfl,fun _ => rfl⟩,fun x no => absurd no (by simp)⟩

/-- All files. -/
theorem shift_files (id : OutputSectionId) (start : Std.U64) (files : Slice (Slice Placement))
    (room : ∀ file ∈ files.val, ∀ p ∈ file.val, InSection p id.val → p.offset.val + start.val < 2^64) :
    Ends (bald_layout_section_init.append_tail_loop0 ⟨files,0⟩ (fun im => im) id start) fun r => Moves (· = id.val) files.val r.slice.val := by
  unfold bald_layout_section_init.append_tail_loop0
  -- The files so far are in what `back` makes of an iterator with the other ones.
  refine Ends.loops (fun x : core.slice.iter.IterMut (Slice Placement) × (core.slice.iter.IterMut (Slice Placement) → core.slice.iter.IterMut (Slice Placement)) =>
      x.1.slice = files ∧ x.1.i ≤ files.val.length ∧ ∀ it, it.slice.val.length = files.val.length → (x.2 it).slice.val.length = files.val.length ∧
        (∀ f, x.1.i ≤ f → (x.2 it).slice.val[f]? = it.slice.val[f]?) ∧ ∀ (f : Nat) (file : Slice Placement), f < x.1.i → files.val[f]? = some file →
          ∃ file', (x.2 it).slice.val[f]? = some file' ∧ Shifted (· = id.val) file.val file'.val) (fun x => files.val.length - x.1.i) ?_
    ⟨rfl,Nat.zero_le _,fun it len => ⟨len,fun _ _ => rfl,fun f _ lt => absurd lt (Nat.not_lt_zero _)⟩⟩
  rintro ⟨it,back⟩ ⟨is,within,made⟩
  dsimp only at is within made
  unfold bald_layout_section_init.append_tail_loop0.body
  dsimp only [uncurry]
  refine Ends.step (next_mut it) fun r ⟨over,go⟩ => ?_
  obtain ⟨o,it1,put⟩ := r
  dsimp only at over go ⊢
  cases o with
  | none =>
    obtain ⟨over,rfl,same⟩ := over rfl
    rw [is] at over
    refine Ends.ret ?_
    dsimp only
    rw [same]
    obtain ⟨l1,_,l3⟩ := made it1 (by rw [is])
    exact ⟨l1,fun f file hf => l3 f file (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hf).1 over) hf⟩
  | some file0 =>
    obtain ⟨here,rfl,put_⟩ := go _ rfl
    rw [is] at here
    have lt := (List.getElem?_eq_some_iff.mp here).1
    simp only [bald_layout_placement.Placements.len,bind_ok]
    refine Ends.step (shift_file id start _ (room _ (List.mem_of_getElem? here))) fun file1 moved => ?_
    refine Ends.ret ⟨⟨is,lt,fun rest_ len => ?_⟩,by dsimp only; omega⟩
    dsimp only
    rw [put_]
    obtain ⟨l1,l2,l3⟩ := made { rest_ with slice := rest_.slice.setAtNat it.i file1 } (by simpa using len)
    refine ⟨l1,fun f le => ?_,fun f file low hf => ?_⟩
    · rw [l2 f (by have : it.i + 1 ≤ f := le; omega)]
      rw [put_at,List.getElem?_set_ne (show it.i ≠ f by have : it.i + 1 ≤ f := le; omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp low with low | rfl
      · exact l3 f file low hf
      · rw [here] at hf
        cases hf
        refine ⟨file1,?_,moved⟩
        rw [l2 _ (Nat.le_refl _)]
        rw [put_at]
        exact List.getElem?_set_self (by rw [len]; exact lt)

theorem append_tail_moves (sections : Slice OutputSection) (placements : Slice (Slice Placement)) (id : OutputSectionId) (size alignment : Std.U64)
    {s : OutputSection} (here : sections.val[id.val]? = some s) (pow : ∃ k, alignment.val = 2^k) (low : s.size.val < 2^32) (few : size.val < 2^63)
    (room : ∀ file ∈ placements.val, ∀ p ∈ file.val, InSection p id.val → p.offset.val < 2^63) :
    Ends (bald_layout_section_init.append_tail sections placements id size alignment) fun r => Moves (· = id.val) placements.val r.2.val := by
  unfold bald_layout_section_init.append_tail
  have inside := (List.getElem?_eq_some_iff.mp here).1
  simp only [OutputSectionId.index,lift,bind_ok]
  refine (read_slice (by rw [small_size]; exact inside)).step fun t t_ => ?_
  have t_ := at_slice t t_
  rw [small_size,here] at t_
  cases t_
  refine (align_returns s.size alignment pow).step fun start up => ?_
  have near := (start_below pow low start up).2
  simp only [core.slice.Slice.iter_mut,bind_ok,uncurry]
  refine Ends.step (shift_files id start placements fun file mf p mp h => by have := room file mf p mp h; omega) fun back moved => ?_
  obtain ⟨z,run,wraps,_⟩ := Straight.plus64 start size (by scalar_tac)
  simp only [run,wraps,bind_ok]
  exact (index_mut_returns (by rw [small_size]; exact inside)).step fun w _ => Ends.ret moved

/-- Every section with a tail is there once, so no placement moves twice. -/
theorem append_tails_moves (behind : Slice Tail) (sections : Slice OutputSection) (placements : Slice (Slice Placement))
    {P : Nat → Prop} {old : List OutputSection} (tails : Tails P old behind.val) (fine : Aligned old) (few : ∀ s ∈ old, s.size.val < 2^63)
    (low : ∀ e ∈ behind.val, ∀ s, sections.val[e.1.val]? = some s → s.size.val < 2^32) (same : sections.val.length = old.length)
    (room : ∀ file ∈ placements.val, ∀ p ∈ file.val, p.offset.val < 2^63) :
    Ends (append_tails none behind sections placements) fun r => Moves P placements.val r.2.val := by
  unfold append_tails append_tails_loop
  simp only [bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,uncurry]
  refine Ends.loops (fun x : core.slice.iter.Iter Tail × Slice OutputSection × Slice (Slice Placement) =>
      x.1.slice = behind ∧ x.1.i ≤ behind.val.length ∧ Raised sections.val x.2.1.val ∧ (∀ (j : Nat) (e : Tail), x.1.i ≤ j → behind.val[j]? = some e → x.2.1.val[e.1.val]? = sections.val[e.1.val]?) ∧
      Moves (fun y => ∃ (j : Nat) (e : Tail), j < x.1.i ∧ behind.val[j]? = some e ∧ e.1.val = y) placements.val x.2.2.val) (fun x => behind.val.length - x.1.i) ?_
    ⟨rfl,Nat.zero_le _,⟨rfl,fun _ s h => ⟨s.size,h,Nat.le_refl _⟩⟩,fun _ _ _ _ => rfl,.refl _ _⟩
  rintro ⟨it,now,places⟩ ⟨is,within,raised,later,moved⟩
  dsimp only at is within raised later moved
  unfold append_tails_loop.body
  dsimp only [uncurry]
  refine (element_returns it).step fun x next => ?_
  obtain ⟨keeps,_,go⟩ := next_element x next
  obtain ⟨o,it1⟩ := x
  dsimp only at keeps go
  cases o with
  | none =>
    refine Ends.ret (moved.trans (.refl P _) (fun y h => ?_) fun _ => id)
    obtain ⟨j,e,_,h1,rfl⟩ := h
    obtain ⟨_,_,_,p⟩ := tails.each e (List.mem_of_getElem? h1)
    exact p
  | some e =>
    obtain ⟨at_,next_⟩ := go e rfl
    rw [is] at at_ keeps
    obtain ⟨s,was,what,_⟩ := tails.each e (List.mem_of_getElem? at_)
    have mine := later it.i e (Nat.le_refl _) at_
    have inside : e.1.val < sections.val.length := by rw [same]; exact (List.getElem?_eq_some_iff.mp was).1
    have here := List.getElem?_eq_getElem inside
    have low := low e (List.mem_of_getElem? at_) _ here
    have fine := fine s (List.mem_of_getElem? was)
    have few := few s (List.mem_of_getElem? was)
    have once (j : Nat) (e' : Tail) (ne : j ≠ it.i) (at' : behind.val[j]? = some e') : e'.1.val ≠ e.1.val := fun eq => by
      have a : (behind.val.map (·.1.val))[it.i]? = some e.1.val := by rw [List.getElem?_map,at_]; rfl
      have b : (behind.val.map (·.1.val))[j]? = some e.1.val := by rw [List.getElem?_map,at',Option.map_some,eq]
      exact ne ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp a).1 tails.once).mp (a.trans b.symm)).symm
    obtain ⟨id,size,alignment⟩ := e
    cases what
    dsimp only at mine inside here low once
    have free : ∀ file ∈ places.val, ∀ p ∈ file.val, InSection p id.val → p.offset.val < 2^63 := by
      intro file mf p mp h
      obtain ⟨f,hf⟩ := List.mem_iff_getElem?.mp mf
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mp
      have lt : f < placements.val.length := by rw [← moved.1]; exact (List.getElem?_eq_some_iff.mp hf).1
      obtain ⟨file',h1,h2⟩ := moved.2 f _ (List.getElem?_eq_getElem lt)
      rw [hf] at h1
      cases h1
      have lt' : i < placements.val[f].val.length := by rw [← h2.1]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨q,h3,h4,h5⟩ := h2.2 i _ (List.getElem?_eq_getElem lt')
      rw [hi] at h3
      cases h3
      have : p = placements.val[f].val[i] := h5 fun x hx ⟨j,e,low,h6,h7⟩ => by
        have : InSection p x := by unfold InSection at hx ⊢; rw [h4]; exact hx
        exact once j e (by omega) h6 (by rw [h7,← this.2,h.2])
      rw [this]
      exact room _ (List.getElem_mem lt) _ (List.getElem_mem lt')
    simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,uncurry]
    refine Ends.step ((append_tail_moves now places id s.size s.align (mine.trans here) fine low few free).gives
      (append_tail_gives _ places id s.size s.align (mine.trans here) fine low few)) fun w ⟨went,z,set_,more⟩ => ?_
    obtain ⟨new,places1⟩ := w
    dsimp only at set_ went
    refine Ends.ret ⟨⟨keeps,by dsimp only; rw [next_]; exact (List.getElem?_eq_some_iff.mp at_).1,⟨?_,fun x t hx => ?_⟩,fun j e' le at' => ?_,?_⟩,by
      have := (List.getElem?_eq_some_iff.mp at_).1; dsimp only; omega⟩
    · show new.val.length = _
      rw [set_,List.length_set]; exact raised.1
    · show ∃ size, new.val[x]? = _ ∧ _
      rw [set_]
      by_cases eq : id.val = x
      · subst eq
        rw [here] at hx
        cases hx
        exact ⟨z,List.getElem?_set_self (by rw [raised.1]; exact inside),by omega⟩
      · rw [List.getElem?_set_ne eq]; exact raised.2 x t hx
    · show new.val[e'.1.val]? = _
      dsimp only at le
      rw [set_,List.getElem?_set_ne (Ne.symm (once j e' (by omega) at'))]
      exact later j e' (by omega) at'
    · dsimp only
      refine moved.trans went (fun y ⟨j,e,low,h⟩ => ⟨j,e,by omega,h⟩) fun y eq => ⟨it.i,_,by omega,at_,eq.symm⟩

#print axioms append_tails_moves
end bald_layout_bin_merge_finish
