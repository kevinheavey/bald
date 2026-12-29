import PeWalkExpand

/-! The sections of an object that go with others: `children` lists each that selection kept, in the order of what they go with. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc PeWalkStep PeWalkExpand
open PartialLoop (bound)
namespace PeWalkRows
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Pair := Std.U32 × Std.U32

/-- What a section with this role goes with. -/
def parent? : Option (bald_pe_comdat.Comdat (σ := σ)) → Option bald_pe_write_types.InputSectionId
  | some (.Associative p) => some p
  | some (.LocalOnlyAssociative p) => some p
  | _ => none

omit [Foreign σ] [Calls σ] in
theorem sorts (s : Slice Pair) : ∃ out, core.slice.Slice.sort_unstable (Pair.Insts.CoreCmpOrd core.cmp.OrdU32 core.cmp.OrdU32) s = ok out ∧
    out.val.Perm s.val ∧ Sorted out.val := by
  let below (a b : Pair) : Bool := decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val < b.2.val)
  have part (x y : Std.U32) : core.cmp.impls.PartialOrdU32.partial_cmp x y = some (compare x.val y.val) := rfl
  have lt (a b : Pair) : (Pair.Insts.CoreCmpOrd core.cmp.OrdU32 core.cmp.OrdU32).partialOrdInst.lt a b = ok (below a b) := by
    obtain ⟨a, s⟩ := a
    obtain ⟨b, t⟩ := b
    simp only [core.cmp.PartialOrd.lt_body, core.tuple.PartialOrdPair.partial_cmp, below, liftFun2, lift, part, bind_ok, bind_tc_ok]
    rcases Nat.lt_trichotomy a.val b.val with h | h | h
    · simp [Nat.compare_eq_lt.mpr h, h]
    · rcases Nat.lt_trichotomy s.val t.val with k | k | k
      · simp [Nat.compare_eq_eq.mpr h, Nat.compare_eq_lt.mpr k, h, k]
      · simp [Nat.compare_eq_eq.mpr h, Nat.compare_eq_eq.mpr k, h, k]
      · simp [Nat.compare_eq_eq.mpr h, Nat.compare_eq_gt.mpr k, h, show ¬ s.val < t.val by omega]
    · simp [Nat.compare_eq_gt.mpr h, show ¬ a.val < b.val by omega, show ¬ a.val = b.val by omega]
  have order : (∀ a b, below a b = true → below b a = false) ∧ ∀ a b c, below b a = false → below c b = false → below c a = false := by
    constructor
    · intro a b h; simp only [below, decide_eq_true_eq, decide_eq_false_iff_not] at *; omega
    · intro a b c h g; simp only [below, decide_eq_false_iff_not] at *; omega
  obtain ⟨out, run, perm, sorted⟩ := Straight.result (core.slice.Slice.sort_unstable.spec _ s below ⟨lt, order⟩)
  refine ⟨out, run, perm, sorted.imp fun {a b} h => ?_⟩
  simp only [below, decide_eq_false_iff_not] at h
  omega

omit [Foreign σ] [Calls σ] in
/-- An enumerated slice gives its elements with their numbers. -/
theorem next_ok {T : Type} {s : Slice T} {n : Nat} {count : Std.Usize} {o it'}
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) ⟨⟨s, n⟩, count⟩ = ok (o, it')) :
    (∃ x, s.val[n]? = some x ∧ o = some (count, x) ∧ it'.iter.slice = s ∧ it'.iter.i = n+1 ∧ it'.count.val = count.val+1) ∨ s.val.length ≤ n ∧ o = none := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at h
  have next : (core.iter.traits.iterator.IteratorSliceIter T).next ⟨s, n⟩ = core.slice.iter.IteratorSliceIter.next ⟨s, n⟩ := rfl
  rw [next] at h
  by_cases inside : n < s.val.length
  · have one : core.slice.iter.IteratorSliceIter.next ⟨s, n⟩ = ok (some s.val[n], ⟨s, n+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, inside]
      rfl
    rw [one] at h
    simp only [bind_ok, uncurry] at h
    obtain ⟨c, hc, h⟩ := bound h
    cases ok_injective h
    refine .inl ⟨s.val[n], List.getElem?_eq_getElem inside, rfl, rfl, rfl, ?_⟩
    have := UScalar.add_equiv count 1#usize
    rw [hc] at this
    simpa using this.2.1
  · have one : core.slice.iter.IteratorSliceIter.next ⟨s, n⟩ = ok (none, ⟨s, n⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, inside]
    rw [one] at h
    simp only [bind_ok, uncurry] at h
    cases ok_injective h
    exact .inr ⟨Nat.le_of_not_lt inside, rfl⟩

omit [Calls σ] in
/-- **The list is sorted and complete.** -/
theorem rows_exact {kept : Slice Bool} {roles : Slice (Option (bald_pe_comdat.Comdat (σ := σ)))} {rows : alloc.vec.Vec Pair}
    (run : walk.children kept roles = ok rows) : Sorted rows.val ∧
      ∀ (i : Nat) role p, roles.val[i]? = some role → parent? role = some p → kept.val[i]? = some true → i < 2^32 → ∃ c : Std.U32, (p, c) ∈ rows.val ∧ c.val = i := by
  unfold walk.children at run
  obtain ⟨i, hi, run⟩ := bound run
  cases ok_injective hi
  obtain ⟨iter, hiter, run⟩ := bound run
  cases ok_injective hiter
  obtain ⟨found, loop_, run⟩ := bound run
  -- What the loop has listed so far.
  let Has (n : Nat) (rows : List Pair) : Prop := ∀ (i : Nat) role p, i < n → roles.val[i]? = some role → parent? role = some p → kept.val[i]? = some true →
    i < 2^32 → ∃ c : Std.U32, (p, c) ∈ rows ∧ c.val = i
  have all : Has roles.val.length found.val := by
    unfold walk.children_loop at loop_
    refine PartialLoop.returns (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter _) × alloc.vec.Vec Pair =>
      x.1.iter.slice = roles ∧ x.1.count.val = x.1.iter.i ∧ Has x.1.iter.i x.2.val) (fun y => Has roles.val.length y.val) ?_
      ⟨rfl, rfl, fun i _ _ h => absurd h (Nat.not_lt_zero i)⟩ loop_
    rintro ⟨⟨⟨s, n⟩, count⟩, rows⟩ r ⟨rfl, same, has⟩ step
    dsimp only at same has step
    let After : ControlFlow (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter _) × alloc.vec.Vec Pair) (alloc.vec.Vec Pair) → Prop
      | .cont y => y.1.iter.slice = s ∧ y.1.count.val = y.1.iter.i ∧ Has y.1.iter.i y.2.val
      | .done y => Has s.val.length y.val
    suffices After r by cases r <;> exact this
    unfold walk.children_loop.body at step
    obtain ⟨⟨o, it'⟩, hn, step⟩ := bound step
    rcases next_ok hn with ⟨role, at_, rfl, h1, h2, h3⟩ | ⟨far, rfl⟩
    · simp only [uncurry] at step
      -- Either the section goes with none that matters, or it is listed.
      have skip : (∀ p, parent? role = some p → kept.val[n]? = some true → False) → r = .cont (it', rows) → After r := by
        rintro no rfl
        refine ⟨h1, by rw [h3, h2, same], ?_⟩
        rw [h2]
        intro i role' p lt at' goes stays small
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
        · exact has i role' p lt at' goes stays small
        · cases at_.symm.trans at'; exact (no p goes stays).elim
      have goes : ∀ p : bald_pe_write_types.InputSectionId, parent? role = some p → (do
            let b ← Slice.index_usize kept count
            if b then do
              let i ← bald_pe_write_types.InputSectionId.index p
              let i1 ← lift (UScalar.cast .U32 i)
              let i2 ← lift (UScalar.cast .U32 count)
              let rows1 ← alloc.vec.Vec.push rows (i1, i2)
              ok (ControlFlow.cont (it', rows1))
            else ok (ControlFlow.cont (it', rows))) = ok r → After r := by
        intro p is step
        obtain ⟨b, hb, step⟩ := bound step
        have hb := index_ok hb
        rw [same] at hb
        cases b with
        | false =>
          cases ok_injective step
          exact skip (fun _ _ stays => by rw [hb] at stays; cases stays) rfl
        | true =>
          simp only [ite_true, bald_pe_write_types.InputSectionId.index, bind_ok, lift] at step
          obtain ⟨rows1, pushed, step⟩ := bound step
          cases ok_injective step
          have pushed : rows1.val = rows.val ++ [(UScalar.cast .U32 (UScalar.cast .Usize p : Std.Usize), UScalar.cast .U32 count)] := by
            unfold alloc.vec.Vec.push at pushed
            dsimp only at pushed
            split at pushed
            · cases ok_injective pushed; simp
            · simp at pushed
          refine ⟨h1, by rw [h3, h2, same], ?_⟩
          rw [h2]
          intro i role' q lt at' goes stays small
          dsimp only
          rw [pushed]
          rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
          · obtain ⟨c, mem, is⟩ := has i role' q lt at' goes stays small
            exact ⟨c, List.mem_append_left _ mem, is⟩
          · cases at_.symm.trans at'
            cases is.symm.trans goes
            refine ⟨UScalar.cast .U32 count, List.mem_append_right _ ?_, ?_⟩
            · have back : UScalar.cast .U32 (UScalar.cast .Usize p : Std.Usize) = p := by
                apply UScalar.eq_of_val_eq
                have := p.hBounds
                have wide := System.Platform.numBits_eq
                simp only [UScalar.cast_val_eq, UScalarTy.numBits]
                rw [Nat.mod_eq_of_lt (a := p.val) (by rcases wide with e | e <;> rw [e] <;> scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)]
              simp [back]
            · simp only [UScalar.cast_val_eq, UScalarTy.numBits, same]
              exact Nat.mod_eq_of_lt small
      cases role with
      | none => exact skip (by simp [parent?]) (ok_injective step).symm
      | some role =>
        cases role with
        | Associative p => exact goes p rfl step
        | LocalOnlyAssociative p => exact goes p rfl step
        | _ => exact skip (by simp [parent?]) (ok_injective step).symm
    · cases ok_injective step
      exact fun i role p lt => has i role p (Nat.lt_of_lt_of_le lt far)
  obtain ⟨⟨s, back⟩, hs, run⟩ := bound run
  obtain ⟨sorted, hsort, run⟩ := bound run
  cases ok_injective run
  cases ok_injective hs
  obtain ⟨out, one, perm, order⟩ := sorts found.slice
  cases ok_injective (hsort.symm.trans one)
  refine ⟨order, fun i role p at_ goes stays small => ?_⟩
  obtain ⟨c, mem, is⟩ := all i role p (List.getElem?_eq_some_iff.mp at_).1 at_ goes stays small
  exact ⟨c, perm.mem_iff.mpr mem, is⟩

#print axioms rows_exact
end PeWalkRows
