import EndSharePack
import EndShareOrder

/-! `lay_out`: a table in which each name has its bytes and a zero after them, where its offset says. -/
open Aeneas Aeneas.Std Result ControlFlow bald_string_tail
open EndShareLines (packed)
namespace EndShareWrite
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open WasmRun CollectRuns

theorem numbers (n : Nat) : ∀ {lo hi : Std.U32}, hi.val-lo.val = n →
    ∃ xs, (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32).Yields ⟨lo, hi⟩ xs ∧ xs.map UScalar.val = List.range' lo.val n := by
  induction n with
  | zero =>
    intro lo hi e
    refine ⟨[], .nil (t := ⟨lo, hi⟩) ?_, rfl⟩
    change core.iter.range.IteratorRange.next core.iter.range.StepU32 _ = _
    simp [core.iter.range.IteratorRange.next, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdU32.lt, show ¬ lo.val < hi.val by omega]
  | succ n ih =>
    intro lo hi e
    have lt : lo.val < hi.val := by omega
    have small : lo.val < Std.U32.max := by scalar_tac
    let j := UScalar.ofNatCore (ty := .U32) (lo.val+1) (Nat.lt_of_le_of_lt lt hi.bv.isLt)
    obtain ⟨xs, yields, vals⟩ := ih (lo := j) (hi := hi) (by show hi.val-(lo.val+1) = n; omega)
    refine ⟨lo :: xs, .cons (t := ⟨j, hi⟩) ?_ yields, by rw [List.map_cons, vals]; rfl⟩
    change core.iter.range.IteratorRange.next core.iter.range.StepU32 _ = _
    simp [core.iter.range.IteratorRange.next, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdU32.lt,
      core.iter.range.UScalarStep.forward_checked, lt, small]
    apply UScalar.eq_of_val_eq
    rfl

/-- What the sorts return. -/
theorem sorted_ok {names : Slice (Slice Std.U8)} {keys out : Slice Key} (inside : ∀ k ∈ keys.val, k.2.val < names.val.length)
    {cmp} (is : ∀ a b, cmp a b = lay_out.closure_1.Insts.CoreOpsFunctionFnPairShared5PairU64U32Shared6PairU64U32Ordering.call names (a, b))
    (run : bald_par.sort.unstable cmp keys = ok out) : out.val.Perm keys.val := by
  obtain ⟨out', run', perm, -⟩ := ParLaws.unstable_ok (EndShareOrder.ordered inside is)
  cases same (run'.symm.trans run)
  exact perm

theorem finish {names : Slice (Slice Std.U8)} (honest : Honest (σ := σ)) {par : Option bald_par.Par} {start : Std.Usize} (small : names.val.length+2^14 ≤ Std.Usize.max)
    {sorted : Slice Key} (ids : (sorted.val.map (·.2.val)).Perm (List.range names.val.length))
    {bytes : alloc.vec.Vec Std.U8} {offsets : alloc.vec.Vec Std.U64} (run : pack par names sorted start = ok (bytes, offsets))
    {i : Nat} {n : Slice Std.U8} (at_ : names.val[i]? = some n) :
    ∃ o : Std.U64, offsets.val[i]? = some o ∧ start.val ≤ o.val ∧ (bytes.val.drop o.val).take (n.val.length+1) = n.val ++ [0#u8] := by
  have count : sorted.val.length = names.val.length := by simpa using ids.length_eq
  obtain ⟨front, size, whole, each⟩ := pack_ok honest (by omega) run
  have mem : i ∈ sorted.val.map (·.2.val) := ids.mem_iff.mpr (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1)
  obtain ⟨k, mem', rfl⟩ := List.mem_map.mp mem
  obtain ⟨j, lt, here⟩ := List.mem_iff_getElem.mp mem'
  obtain ⟨k', n', o, key, line, there, value⟩ := each j lt
  cases (List.getElem?_eq_getElem lt).symm.trans key
  rw [here] at there key
  have : n' = n.val := by
    have : (lines names sorted)[j]? = some (((names.val[k.2.val]?).map (·.val)).getD []) := by simp [lines, key]
    rw [this, at_] at line
    exact (Option.some.inj line).symm
  subst this
  obtain ⟨le, text⟩ := EndShareLines.place 0#u8 (lines names sorted) line rfl
  refine ⟨o, there, by omega, ?_⟩
  generalize (packed 0#u8 none ((lines names sorted).take (j+1))).length = total at *
  have fits : total-1-n.val.length+(n.val.length+1) ≤ (packed 0#u8 none (lines names sorted)).length := by
    have := congrArg List.length text
    simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton] at this
    omega
  rw [whole, value, show start.val+total-1-n.val.length = front.length+(total-1-n.val.length) by omega, ← List.drop_drop,
    List.drop_left, text]

theorem same_map {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    (∀ x ∈ xs, ∀ y, R x y → g y = f x) → ys.map g = xs.map f := by
  induction h with
  | nil => exact fun _ => rfl
  | cons h _ ih => exact fun e => by rw [List.map_cons, List.map_cons, e _ (by simp) _ h, ih fun x mem => e x (by simp [mem])]

theorem borrowed {keys : alloc.vec.Vec Key} {s : Slice Key} {back : Slice Key → alloc.vec.Vec Key}
    (h : lift (alloc.vec.Vec.deref_mut keys) = ok (s, back)) : s.val = keys.val ∧ ∀ out : Slice Key, (back out).val = out.val := by
  have := lifted h
  simp only [alloc.vec.Vec.deref_mut, Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨rfl, fun _ => rfl⟩

theorem ids_ok {names : Slice (Slice Std.U8)} {s out : Slice Key} (ids : s.val.map (·.2.val) = List.range names.val.length)
    {cmp} (is : ∀ a b, cmp a b = lay_out.closure_1.Insts.CoreOpsFunctionFnPairShared5PairU64U32Shared6PairU64U32Ordering.call names (a, b))
    (run : bald_par.sort.unstable cmp s = ok out) : (out.val.map (·.2.val)).Perm (List.range names.val.length) := by
  refine ids ▸ (sorted_ok (fun k mem => ?_) is run).map _
  have : k.2.val ∈ s.val.map (·.2.val) := List.mem_map_of_mem mem
  rw [ids] at this
  exact List.mem_range.mp this

/-- `lay_out` packs all names in some order. -/
theorem lay_out_packs {par : Option bald_par.Par} {names : Slice (Slice Std.U8)} {start : Std.Usize}
    {bytes : alloc.vec.Vec Std.U8} {offsets : alloc.vec.Vec Std.U64} (run : lay_out par names start = ok (bytes, offsets)) :
    ∃ sorted, (sorted.val.map (·.2.val)).Perm (List.range names.val.length) ∧ pack par names sorted start = ok (bytes, offsets) := by
  unfold lay_out at run
  unbind run with r, h1
  unbind run with count, h2
  unbind run with sorted, h3
  have count_ : count.val = names.val.length := by
    rcases WasmRun.small h1 with ⟨x, rfl, is⟩ | rfl
    · cases same h2; exact is
    · simp [core.result.Result.expect] at h2
  have deref_ : (alloc.vec.Vec.deref sorted).val = sorted.val := Slice.from_val _ _
  refine ⟨alloc.vec.Vec.deref sorted, ?_, run⟩
  rw [deref_]
  cases par with
  | none =>
    dsimp only at h3
    unbind h3 with m, h4
    unbind h3 with keys, h5
    unbind h3 with ⟨s, back⟩, h6
    simp only [uncurry_apply_pair] at h3
    unbind h3 with out, h7
    cases same h3
    cases same h4
    obtain ⟨s_, back_⟩ := borrowed h6
    rw [back_]
    obtain ⟨xs, yields, vals⟩ := numbers names.val.length (lo := 0#u32) (hi := count) (by rw [count_]; rfl)
    have call : ∀ x k f', lay_out.closure.Insts.CoreOpsFunctionFnMutTupleU32PairU64U32.call_mut names x = ok (k, f') → f' = names ∧ k.2 = x := by
      intro x k f' h
      unfold lay_out.closure.Insts.CoreOpsFunctionFnMutTupleU32PairU64U32.call_mut at h
      unbind h with p, h8
      cases same h
      unfold lay_out.closure.Insts.CoreOpsFunctionFnTupleU32PairU64U32.call at h8
      unbind h8 with a, h9
      unbind h8 with b, h10
      unbind h8 with c, h11
      cases same h8
      exact ⟨rfl, rfl⟩
    have all := collected (fn := lay_out.closure.Insts.CoreOpsFunctionFnMutTupleU32PairU64U32) (fun x k f' h => (call x k f' h).1) yields h5
    refine ids_ok ?_ (fun a b => ?_) h7
    · rw [s_, List.range_eq_range']
      refine Eq.trans ?_ vals
      exact same_map all fun x _ k h => by rw [(call x k _ h).2]
    · dsimp only
      unfold lay_out.closure_1.Insts.CoreOpsFunctionFnMutPairShared5PairU64U32Shared6PairU64U32Ordering.call_mut
      cases lay_out.closure_1.Insts.CoreOpsFunctionFnPairShared5PairU64U32Shared6PairU64U32Ordering.call names (a, b) using Result.cases <;> simp
  | some par =>
    dsimp only at h3
    unbind h3 with it, h4
    unbind h3 with e, h5
    unbind h3 with step, h6
    unbind h3 with ml, h7
    unbind h3 with m, h8
    unbind h3 with keys, h9
    unbind h3 with ⟨s, back⟩, h10
    simp only [uncurry_apply_pair] at h3
    unbind h3 with out, h11
    cases same h3
    obtain ⟨s_, back_⟩ := borrowed h10
    rw [back_]
    change (ok _ : Result _) = _ at h4
    cases same h4
    change (ok _ : Result _) = _ at h5
    cases same h5
    change (ok _ : Result _) = _ at h7
    cases same h7
    change (ok _ : Result _) = _ at h8
    cases same h8
    obtain ⟨ys, numbered, vals, nums⟩ := ParLaws.numbered_ok names.val 0 (by have := names.property; omega)
    have gives := ParLaws.gives_enumerate (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Slice Std.U8))
      (ParLaws.gives_iter par names) numbered
    have all := each_all (ParLaws.collect_map (inst := rayon.iter.len.MinLen.Insts.RayonIterParallelIterator
      (rayon.iter.enumerate.Enumerate.Insts.RayonIterIndexedParallelIteratorPairUsizeClause0_Clause0_Item
        (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Slice Std.U8)))) gives _ () h9)
    refine ids_ok ?_ (fun a b => rfl) h11
    rw [s_, List.range_eq_range']
    refine Eq.trans ?_ nums
    refine same_map all fun x mem k h => ?_
    have low : x.1.val < 2^32 := by
      have : x.1.val ∈ ys.map (·.1.val) := List.mem_map_of_mem mem
      rw [nums, List.mem_range'_1] at this
      have := count.hBounds
      scalar_tac
    change lay_out.closure_2.Insts.CoreOpsFunctionFnTuplePairUsizeShared3Shared4SliceU8PairU64U32.call () x = _ at h
    unfold lay_out.closure_2.Insts.CoreOpsFunctionFnTuplePairUsizeShared3Shared4SliceU8PairU64U32.call at h
    unbind h with a, h12
    unbind h with b, h13
    cases same h
    show b.val = _
    rw [lifted h13, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt low

/-- **`lay_out`:** each name is in the bytes at its offset, with a zero after it. -/
theorem lay_out_ok (honest : Honest (σ := σ)) {par : Option bald_par.Par} {names : Slice (Slice Std.U8)} {start : Std.Usize}
    (small : names.val.length+2^14 ≤ Std.Usize.max)
    {bytes : alloc.vec.Vec Std.U8} {offsets : alloc.vec.Vec Std.U64} (run : lay_out par names start = ok (bytes, offsets))
    {i : Nat} {n : Slice Std.U8} (at_ : names.val[i]? = some n) :
    ∃ o : Std.U64, offsets.val[i]? = some o ∧ start.val ≤ o.val ∧ (bytes.val.drop o.val).take (n.val.length+1) = n.val ++ [0#u8] := by
  obtain ⟨sorted, ids, run⟩ := lay_out_packs run
  exact finish honest small ids run at_

theorem packed_names (before : Option (List Std.U8)) (ls : List (List Std.U8)) :
    ∃ ns : List (List Std.U8), (∀ n ∈ ns, n ∈ ls) ∧ packed 0#u8 before ls = (ns.map (· ++ [0#u8])).flatten := by
  induction ls generalizing before with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons l ls ih =>
    obtain ⟨ns, from_, is⟩ := ih (some l)
    rw [packed, is]
    split
    · exact ⟨l :: ns, fun n mem => (List.mem_cons.mp mem).elim (fun e => e ▸ List.mem_cons_self) fun mem => List.mem_cons_of_mem _ (from_ n mem), by simp⟩
    · exact ⟨ns, fun n mem => List.mem_cons_of_mem _ (from_ n mem), by simp⟩

/-- **Nothing else is in the table:** after `start` bytes, it consists of some of the names, with a zero after each. -/
theorem lay_out_only (honest : Honest (σ := σ)) {par : Option bald_par.Par} {names : Slice (Slice Std.U8)} {start : Std.Usize}
    (small : names.val.length+2^14 ≤ Std.Usize.max)
    {bytes : alloc.vec.Vec Std.U8} {offsets : alloc.vec.Vec Std.U64} (run : lay_out par names start = ok (bytes, offsets)) :
    ∃ (front : List Std.U8) (ns : List (List Std.U8)), front.length = start.val ∧ (∀ n ∈ ns, ∃ s ∈ names.val, s.val = n) ∧ bytes.val = front ++ (ns.map (· ++ [0#u8])).flatten := by
  obtain ⟨sorted, ids, run⟩ := lay_out_packs run
  have count : sorted.val.length = names.val.length := by simpa using ids.length_eq
  obtain ⟨front, size, whole, -⟩ := pack_ok honest (by omega) run
  obtain ⟨ns, from_, is⟩ := packed_names none (lines names sorted)
  refine ⟨front, ns, size, fun n mem => ?_, by rw [whole, is]⟩
  obtain ⟨k, km, rfl⟩ := List.mem_map.mp (from_ n mem)
  have : k.2.val < names.val.length := List.mem_range.mp (ids.mem_iff.mp (List.mem_map_of_mem km))
  exact ⟨_, List.getElem_mem this, by simp [List.getElem?_eq_getElem this]⟩

/-- On a 64-bit host no table is too long, as `lay_out` stops at 2^32 names. -/
theorem lay_out_wide (honest : Honest (σ := σ)) (wide : 2^32+2^14 ≤ Std.Usize.max) {par : Option bald_par.Par} {names : Slice (Slice Std.U8)} {start : Std.Usize}
    {bytes : alloc.vec.Vec Std.U8} {offsets : alloc.vec.Vec Std.U64} (run : lay_out par names start = ok (bytes, offsets))
    {i : Nat} {n : Slice Std.U8} (at_ : names.val[i]? = some n) :
    ∃ o : Std.U64, offsets.val[i]? = some o ∧ start.val ≤ o.val ∧ (bytes.val.drop o.val).take (n.val.length+1) = n.val ++ [0#u8] := by
  have some_ : names.val.length < 2^32 := by
    have := run
    unfold lay_out at this
    unbind this with r, h1
    unbind this with count, h2
    rcases WasmRun.small h1 with ⟨x, rfl, is⟩ | rfl
    · have : names.val.length = x.val := is.symm
      rw [this]; exact x.hBounds
    · simp [core.result.Result.expect] at h2
  exact lay_out_ok honest (by omega) run at_

#print axioms lay_out_ok
#print axioms lay_out_only
#print axioms lay_out_wide

end EndShareWrite
