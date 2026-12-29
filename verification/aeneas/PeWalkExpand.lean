import PeWalkStep

/-! What a worker does for a section: all of its relocations, then the sections that go with it. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc PeWalkStep
open PartialLoop (bound)
namespace PeWalkExpand
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum or a difference.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
variable {S : Type} {marks : walk.Marks S} {here : Std.Usize} {log : S → Asked} {noted : S → List (Std.Usize × Std.Usize)}

/-- Rows of sections with what they go with, by that. -/
def Sorted (rows : List (Std.U32 × Std.U32)) : Prop := rows.Pairwise fun a b => a.1.val ≤ b.1.val

/-- What the rows before `si` and the others are, for the binary search. -/
def cut (rows : List (Std.U32 × Std.U32)) (si : Nat) : Nat := (rows.takeWhile fun r => decide (r.1.val < si)).length

omit [Foreign σ] [Calls σ] in
theorem cut_exact : ∀ {rows : List (Std.U32 × Std.U32)} {si : Nat}, Sorted rows → ∀ i (h : i < rows.length),
    (rows[i].1.val < si ↔ i < cut rows si)
  | r :: rows, si, sorted, i, h => by
    have rest := List.pairwise_cons.mp sorted
    unfold cut
    rw [List.takeWhile_cons]
    by_cases low : r.1.val < si
    · simp only [low, decide_true, ite_true, List.length_cons]
      cases i with
      | zero => simp [low]
      | succ i =>
        have := cut_exact (si := si) rest.2 i (by simpa using h)
        unfold cut at this
        simpa using this
    · simp only [low, decide_false, Bool.false_eq_true, ite_false, List.length_nil, Nat.not_lt_zero, iff_false]
      cases i with
      | zero => exact low
      | succ i =>
        have := rest.1 _ (List.getElem_mem (by simpa using h))
        simp only [List.getElem_cons_succ]
        omega

/-- What the turn has done after some marks. -/
def So (here : Std.Usize) (log : S → Asked) (noted : S → List (Std.Usize × Std.Usize)) (leads : Key → Option Ref) (s : S) (stack : Stack) (more : List Std.Usize) (s' : S) (stack' : Stack)
    (has : Asked → Prop) : Prop :=
  ∃ asked, log s' = log s ++ asked ∧ noted s' = noted s ++ more.map (here, ·) ∧ Did leads asked stack stack' ∧ has asked

/-- The sections that go with this one have their marks. -/
theorem children_exact (l : Logged marks here log noted) {leads : Key → Option Ref} {rows : Slice (Std.U32 × Std.U32)} (sorted : Sorted rows.val)
    {start si : Std.Usize} (from_ : start.val = cut rows.val si.val) {s s' : S} {stack stack' : Stack}
    (run : walk.Graph.expand_loop0_loop0 marks start rows s stack here si = ok (s', stack')) :
    So here log noted leads s stack [] s' stack' fun asked => ∀ p c n, (p, c) ∈ rows.val → p.val = si.val →
      bald_pe_write_types.InputSectionRef.from_indices_unchecked here (UScalar.cast .Usize c) = ok n → ∃ new, (.node n, new) ∈ asked := by
  unfold walk.Graph.expand_loop0_loop0 at run
  have wide (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp
  refine PartialLoop.returns (fun x : Std.Usize × S × Stack => start.val ≤ x.1.val ∧ So here log noted leads s stack [] x.2.1 x.2.2 fun asked =>
      ∀ j p c n, start.val ≤ j → j < x.1.val → rows.val[j]? = some (p, c) →
        bald_pe_write_types.InputSectionRef.from_indices_unchecked here (UScalar.cast .Usize c) = ok n → ∃ new, (.node n, new) ∈ asked)
    (fun y => So here log noted leads s stack [] y.1 y.2 fun asked => ∀ p c n, (p, c) ∈ rows.val → p.val = si.val →
      bald_pe_write_types.InputSectionRef.from_indices_unchecked here (UScalar.cast .Usize c) = ok n → ∃ new, (.node n, new) ∈ asked)
    ?_ ⟨Nat.le_refl _, [], by simp, by simp, .nil, fun j _ _ _ a b => absurd b (Nat.not_lt.mpr a)⟩ run
  rintro ⟨i, s1, st1⟩ r ⟨le, asked, h, h', did, has⟩ step
  dsimp only at le h h' did has step
  unfold walk.Graph.expand_loop0_loop0.body at step
  obtain ⟨o, ho, step⟩ := bound step
  have ho : rows.val[i.val]? = o := by cases ok_injective ho; simp
  -- The rows end here, or belong to another section.
  have finish : (∀ p c, o = some (p, c) → p.val ≠ si.val) → So here log noted leads s stack [] s1 st1 fun asked => ∀ p c n, (p, c) ∈ rows.val → p.val = si.val →
      bald_pe_write_types.InputSectionRef.from_indices_unchecked here (UScalar.cast .Usize c) = ok n → ∃ new, (.node n, new) ∈ asked := by
    intro other
    refine ⟨asked, h, h', did, fun p c n mem same ref => ?_⟩
    obtain ⟨j, hj, at_⟩ := List.getElem_of_mem mem
    have low := cut_exact (si := si.val) sorted j hj
    rw [at_, ← from_] at low
    have after : start.val ≤ j := by dsimp only at low; omega
    refine has j p c n after ?_ (by rw [List.getElem?_eq_getElem hj, at_]) ref
    refine Nat.lt_of_not_le fun ge => ?_
    have inside : i.val < rows.val.length := by omega
    have here_ : rows.val[i.val]? = some rows.val[i.val] := List.getElem?_eq_getElem inside
    have ne : rows.val[i.val].1.val ≠ si.val := other _ _ (ho.symm.trans here_)
    have low' := cut_exact (si := si.val) sorted i.val inside
    rw [← from_] at low'
    have : rows.val[i.val].1.val ≤ rows.val[j].1.val := by
      rcases Nat.eq_or_lt_of_le ge with e | lt
      · simp [e]
      · exact List.pairwise_iff_getElem.mp sorted _ _ inside hj lt
    rw [at_] at this
    have this : rows.val[i.val].1.val ≤ p.val := this
    rw [same] at this
    have := low'.mp (Nat.lt_of_le_of_ne this ne)
    omega
  cases o with
  | none => cases ok_injective step; exact finish (by simp)
  | some x =>
    obtain ⟨p, c⟩ := x
    obtain ⟨p', hp, step⟩ := bound step
    cases ok_injective hp
    split at step
    · rename_i same
      obtain ⟨c', hc, step⟩ := bound step
      cases ok_injective hc
      obtain ⟨n, hn, step⟩ := bound step
      obtain ⟨⟨s2, st2⟩, pushed, step⟩ := bound step
      obtain ⟨next, hnext, step⟩ := bound step
      cases ok_injective step
      have hnext : next.val = i.val+1 := by
        have inside : i.val < rows.val.length := (List.getElem?_eq_some_iff.mp ho).1
        obtain ⟨z, one, two, val⟩ := Straight.plusSize i 1#usize (by have := rows.property; simp; omega)
        have : next = z := by
          first
            | exact ok_injective (hnext.symm.trans one)
            | exact (ok_injective hnext).symm.trans two
        subst this
        simpa using val
      obtain ⟨more, k, k', did', has'⟩ := only_push l (leads := leads) pushed
      refine ⟨by dsimp only; omega, asked ++ more, by rw [k, h, List.append_assoc], by rw [k', h'], did.trans did', fun j p1 c1 n1 ge lt at_ ref => ?_⟩
      dsimp only at lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (hnext ▸ lt)) with e | lt
      · rw [e, ho] at at_
        cases at_
        cases ok_injective (hn.symm.trans ref)
        obtain ⟨new, h⟩ := has' n rfl
        exact ⟨new, List.mem_append_right _ h⟩
      · obtain ⟨new, h⟩ := has j p1 c1 n1 ge lt at_ ref
        exact ⟨new, List.mem_append_left _ h⟩
    · rename_i other
      cases ok_injective step
      refine finish fun p1 c1 e same => other ?_
      cases e
      exact UScalar.eq_of_val_eq ((wide p).trans same)

/-- What an iterator gives, one after the other. -/
inductive Yields {I : Type} (inst : core.iter.traits.iterator.Iterator I Std.Usize) : I → List Std.Usize → Prop
  | nil {a a'} (next : inst.next a = ok (none, a')) : Yields inst a []
  | cons {a a' i is} (next : inst.next a = ok (some i, a')) (rest : Yields inst a' is) : Yields inst a (i :: is)

/-- What section `s` leads to: by the symbols of its relocations, and what goes with it. -/
inductive Lead (g : walk.Graph (σ := σ)) (oi si : Std.Usize) (indices : List Std.Usize) (rows : List (Std.U32 × Std.U32)) :
    PeWalkMarks.Edge Ref Key → Prop
  | relocation {i e} (mem : i ∈ indices) (edge : Edge g oi i e) : Lead g oi si indices rows e
  | child {p c n} (mem : (p, c) ∈ rows) (same : p.val = si.val)
      (ref : bald_pe_write_types.InputSectionRef.from_indices_unchecked oi (UScalar.cast .Usize c) = ok n) : Lead g oi si indices rows (.node n)

/-- **A section's turn is right.** -/
theorem loop_exact (l : Logged marks here log noted) {g : walk.Graph (σ := σ)} {leads : Key → Option Ref} (names : Leads g leads)
    {I : Type} {inst : core.iter.traits.iterator.Iterator I Std.Usize} {iter : I} {indices : List Std.Usize} (yields : Yields inst iter indices)
    {rows : Slice (Std.U32 × Std.U32)} (sorted : Sorted rows.val) {si : Std.Usize} {s s' : S} {stack stack' : Stack}
    {object : bald_coff.CoffObject (σ := σ)} {ids : Option (Slice Std.U32)} (at_ : g.objects.val[here.val]? = some object) (known : idsOf g here = ids)
    (run : walk.Graph.expand_loop0 inst marks g iter rows s stack here si object ids = ok (.Ok (), s', stack')) :
    So here log noted leads s stack indices s' stack' fun asked =>
      (∀ n, Lead g here si indices rows.val (.node n) → ∃ new, (.node n, new) ∈ asked) ∧
        ∀ k, Lead g here si indices rows.val (.name k) → ∃ new, (.name k, new) ∈ asked := by
  unfold walk.Graph.expand_loop0 at run
  refine PartialLoop.returns (fun x : I × S × Stack => ∃ before rest, indices = before ++ rest ∧ Yields inst x.1 rest ∧
      So here log noted leads s stack before x.2.1 x.2.2 fun asked => ∀ i ∈ before,
        (∀ n, Edge g here i (.node n) → ∃ new, (.node n, new) ∈ asked) ∧ ∀ k, Edge g here i (.name k) → ∃ new, (.name k, new) ∈ asked)
    (fun y : core.result.Result Unit anyhow.Error × S × Stack => y.1 = .Ok () → So here log noted leads s stack indices y.2.1 y.2.2 fun asked =>
      (∀ n, Lead g here si indices rows.val (.node n) → ∃ new, (.node n, new) ∈ asked) ∧
        ∀ k, Lead g here si indices rows.val (.name k) → ∃ new, (.name k, new) ∈ asked)
    ?_ ⟨[], indices, rfl, yields, [], by simp, by simp, .nil, by simp⟩ run rfl
  rintro ⟨it, s1, st1⟩ r ⟨before, rest, whole, yields, asked, h, h', did, has⟩ step
  dsimp only at yields h h' did step
  unfold walk.Graph.expand_loop0.body at step
  cases yields with
  | nil next =>
    rw [next] at step
    simp only [bind_ok, uncurry] at step
    have low : ∀ i (hi : i < rows.val.length),
        (walk.Graph.expand.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairU32U32Bool inst marks).call_mut si rows.val[i] =
          ok (decide (i < cut rows.val si.val), si) := by
      intro i hi
      have low := cut_exact (si := si.val) sorted i hi
      have same : (UScalar.cast .Usize rows.val[i].1 : Std.Usize) < si ↔ i < cut rows.val si.val := by
        rw [← low]
        show (UScalar.cast .Usize rows.val[i].1 : Std.Usize).val < si.val ↔ _
        rw [show (UScalar.cast .Usize rows.val[i].1 : Std.Usize).val = rows.val[i].1.val by simp]
      change walk.Graph.expand.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairU32U32Bool.call_mut inst marks si rows.val[i] = _
      unfold walk.Graph.expand.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairU32U32Bool.call_mut
      simp only [lift, bind_ok, uncurry]
      rw [decide_eq_decide.mpr same]
    obtain ⟨start, hs, from_⟩ := Straight.result (core.slice.Slice.partition_point.spec _ rows si (cut rows.val si.val)
      (List.takeWhile_sublist _).length_le low)
    rw [hs] at step
    obtain ⟨_, e, step⟩ := bound step
    cases ok_injective e
    obtain ⟨⟨s2, st2⟩, loop_, step⟩ := bound step
    cases ok_injective step
    intro _
    obtain ⟨more, k, k', did', has'⟩ := children_exact l (leads := leads) sorted from_ loop_
    rw [List.append_nil] at whole
    subst whole
    refine ⟨asked ++ more, by rw [k, h, List.append_assoc], by rw [k', h']; simp, did.trans did', fun n e => ?_, fun j e => ?_⟩
    · cases e with
      | relocation mem edge => obtain ⟨new, h⟩ := (has _ mem).1 n edge; exact ⟨new, List.mem_append_left _ h⟩
      | child mem same ref => obtain ⟨new, h⟩ := has' _ _ n mem same ref; exact ⟨new, List.mem_append_right _ h⟩
    · cases e with
      | relocation mem edge => obtain ⟨new, h⟩ := (has _ mem).2 j edge; exact ⟨new, List.mem_append_left _ h⟩
  | @cons _ it' i is next more =>
    rw [next] at step
    simp only [bind_ok, uncurry] at step
    obtain ⟨⟨res, s2, st2⟩, followed, step⟩ := bound step
    cases res with
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at step
      cases ok_injective step
      obtain ⟨new_, k, k', did', nodes, keys⟩ := follow_exact l names at_ known followed
      refine ⟨before ++ [i], is, by simpa using whole, more, asked ++ new_, by rw [k, h, List.append_assoc],
        by rw [k', h']; simp, did.trans did', fun j mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · refine ⟨fun n e => ?_, fun q e => ?_⟩
        · obtain ⟨new, h⟩ := (has j mem).1 n e; exact ⟨new, List.mem_append_left _ h⟩
        · obtain ⟨new, h⟩ := (has j mem).2 q e; exact ⟨new, List.mem_append_left _ h⟩
      · obtain rfl := List.mem_singleton.mp mem
        refine ⟨fun n e => ?_, fun q e => ?_⟩
        · obtain ⟨new, h⟩ := nodes n e; exact ⟨new, List.mem_append_right _ h⟩
        · obtain ⟨new, h⟩ := keys q e; exact ⟨new, List.mem_append_right _ h⟩
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at step
      obtain ⟨r1, hr, step⟩ := bound step
      cases ok_injective step
      intro (bad : r1 = .Ok ())
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr
      subst bad
      dsimp only at hr
      obtain ⟨_, _, hr⟩ := bound hr
      cases ok_injective hr

/-- The numbers of a section's object and of the section there. -/
def object (n : Ref) : Std.Usize := UScalar.cast .Usize n.object
def number (n : Ref) : Std.Usize := UScalar.cast .Usize n.section

/-- **Expanding a section asks for a mark for everything that it leads to**, and queues whatever that is the first to reach. -/
theorem expand_exact {n : Ref} (l : Logged marks (object n) log noted) {g : walk.Graph (σ := σ)} {leads : Key → Option Ref} (names : Leads g leads)
    {I : Type} {inst : core.iter.traits.iterator.Iterator I Std.Usize} {iter : I} {indices : List Std.Usize} (yields : Yields inst iter indices)
    {rows : Slice (Std.U32 × Std.U32)} (sorted : Sorted rows.val) {s s' : S} {stack stack' : Stack}
    (run : walk.Graph.expand inst marks g n iter rows s stack = ok (.Ok (), s', stack')) :
    So (object n) log noted leads s stack indices s' stack' fun asked =>
      (∀ m, Lead g (object n) (number n) indices rows.val (.node m) → ∃ new, (.node m, new) ∈ asked) ∧
        ∀ k, Lead g (object n) (number n) indices rows.val (.name k) → ∃ new, (.name k, new) ∈ asked := by
  unfold walk.Graph.expand at run
  simp only [bald_pe_write_types.InputSectionRef.impl.object, bald_pe_write_types.InputSectionRef.impl.section, bald_pe_write_types.ObjectId.index,
    bald_pe_write_types.InputSectionId.index, bind_ok] at run
  obtain ⟨o, ho, run⟩ := bound run
  have ho := index_ok ho
  obtain ⟨row, hrow, run⟩ := bound run
  have hrow : g.bindings.symbol_ids.val[(object n).val]? = row := by cases ok_injective hrow; simp [alloc.vec.Vec.deref, object]
  obtain ⟨row', hrow', run⟩ := bound run
  obtain ⟨ids, hids, run⟩ := bound run
  have known : idsOf g (object n) = ids := by
    unfold idsOf
    rw [hrow]
    cases ok_injective hrow'
    cases ok_injective hids
    rfl
  obtain ⟨b, _, run⟩ := bound run
  obtain ⟨s1, h1, run⟩ := bound run
  have before : log s1 = log s ∧ noted s1 = noted s := by
    cases b with
    | true => exact l.note_loose _ _ (by simpa using h1)
    | false => cases ok_injective h1; exact ⟨rfl, rfl⟩
  obtain ⟨asked, h, h', did, has⟩ := loop_exact l names yields sorted ho known run
  exact ⟨asked, by rw [h, before.1], by rw [h', before.2], did, has⟩

#print axioms children_exact
#print axioms loop_exact
#print axioms expand_exact
end PeWalkExpand
