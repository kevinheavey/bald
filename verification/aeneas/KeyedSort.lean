import ParLaws
import PartialLoop

/-! Rust's `sort_by_key`, as the catalogs model it: the key of each element is taken once, and the pairs are sorted by their keys. -/
open Aeneas Aeneas.Std Result PartialLoop
namespace KeyedSort

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

def sort {T F K : Type} (key : core.ops.function.FnMut F T K) (ord : core.cmp.Ord K) (s : Slice T) (f : F) : Result (Slice T) :=
  if s.val.length < 2 then ok s else do
    let keyed ← s.val.mapM fun x => do
      let (k, _) ← key.call_mut f x
      ok (k, x)
    if small : keyed.length ≤ Usize.max then do
      let sorted ← bald_par.sort.stable (fun a b => ord.cmp a.1 b.1) (.from keyed small)
      ok (.from (sorted.val.map Prod.snd) (by simp))
    else fail .panic

theorem keyed {T K F : Type} {key : T → Result (K × F)} : ∀ {xs : List T} {out : List (K × T)},
    (xs.mapM fun x => do let (k,_) ← key x; ok (k,x)) = ok out → out.map Prod.snd = xs ∧ ∀ p ∈ out, ∃ f, key p.2 = ok (p.1, f) := by
  intro xs
  induction xs with
  | nil => intro out h; cases (by simpa [pure] using h : [] = out); simp
  | cons x xs ih =>
    intro out h
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bound h
    obtain ⟨ys, hys, h⟩ := bound h
    obtain ⟨⟨k, f⟩, one, hy⟩ := bound hy
    have hy := (by simpa using hy : (k, x) = y)
    have h := (by simpa [pure] using h : y :: ys = out)
    subst hy h
    obtain ⟨a, b⟩ := ih hys
    exact ⟨by simp [a], List.forall_mem_cons.mpr ⟨⟨f, one⟩, b⟩⟩

theorem keyed_order {T K : Type} {ord : core.cmp.Ord K} {rank : K → Nat} (law : ∀ a b, ord.cmp a b = ok (compare (rank a) (rank b))) (xs : List (K × T)) :
    bald_par.sort.Order (fun a b : K × T => ord.cmp a.1 b.1) xs (fun a b => decide (rank a.1 < rank b.1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a _ b _
    exact ⟨_, law _ _, by rw [Bool.eq_iff_iff]; simp [Nat.compare_eq_lt]⟩
  · intro a _ b _ lt
    simp at lt ⊢; omega
  · intro a _ b _ c _ ab bc
    simp at ab bc ⊢; omega

/-- If all keys are equal, then nothing moves. -/
theorem unmoved {T F K : Type} {key : core.ops.function.FnMut F T K} {ord : core.cmp.Ord K} {rank : K → Nat}
    (law : ∀ a b, ord.cmp a b = ok (compare (rank a) (rank b))) {s : Slice T} {f : F} {n : Nat}
    (alike : ∀ x ∈ s.val, ∀ k g, key.call_mut f x = ok (k, g) → rank k = n) : Gives (sort key ord s f) fun r => r = s := by
  intro r h
  unfold sort at h
  split at h
  · exact (by simpa using h : s = r).symm
  · obtain ⟨pairs, all, h⟩ := bound h
    obtain ⟨back, taken⟩ := keyed all
    split at h
    next small =>
      obtain ⟨out, sorted, h⟩ := bound h
      have h := (by simpa using h : _ = r)
      subst h
      obtain ⟨out', run, is⟩ := ParLaws.stable_ok (keyed_order law (Slice.from pairs small).val)
      have := ok_inj (run.symm.trans sorted)
      subst this
      have one : ∀ p ∈ pairs, rank p.1 = n := by
        intro p hp
        obtain ⟨g, called⟩ := taken p hp
        exact alike p.2 (back ▸ List.mem_map_of_mem hp) _ _ called
      have still : out'.val = pairs := by
        rw [is, Slice.from_val]
        refine List.mergeSort_of_pairwise (List.pairwise_of_forall_mem_list fun a ha b hb => ?_)
        simp [one a ha, one b hb]
      exact Slice.ext _ _ (by simp [still, back])
    · simp at h

/-- The result has the same elements, and no element comes after one with a greater key. `rank` turns keys into numbers. -/
theorem sorted {T F K : Type} {key : core.ops.function.FnMut F T K} {ord : core.cmp.Ord K} {rank : K → Nat}
    (law : ∀ a b, ord.cmp a b = ok (compare (rank a) (rank b))) {s : Slice T} {f : F} :
    Gives (sort key ord s f) fun r => r.val.Perm s.val ∧
      r.val.Pairwise fun x y => ∀ k j f1 f2, key.call_mut f x = ok (k, f1) → key.call_mut f y = ok (j, f2) → rank k ≤ rank j := by
  intro r h
  unfold sort at h
  split at h
  next few =>
    have := (by simpa using h : s = r)
    subst this
    refine ⟨.rfl, ?_⟩
    match e : s.val with
    | [] => exact .nil
    | [_] => simp
    | _ :: _ :: _ => rw [e] at few; simp at few
  next =>
    obtain ⟨pairs, all, h⟩ := bound h
    obtain ⟨back, taken⟩ := keyed all
    split at h
    next small =>
      obtain ⟨out, sorted, h⟩ := bound h
      have h := (by simpa using h : _ = r)
      subst h
      have order := keyed_order law (Slice.from pairs small).val
      obtain ⟨out', run, is⟩ := ParLaws.stable_ok order
      have := ok_inj (run.symm.trans sorted)
      subst this
      have moved : out'.val.Perm pairs := by rw [is]; simpa using List.mergeSort_perm pairs _
      refine ⟨by have := moved.map Prod.snd; rw [back] at this; simpa using this, ?_⟩
      have ranked := ParLaws.mergeSort_ordered order.2.1 order.2.2
      rw [← is] at ranked
      simp only [Slice.from_val, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ ranked
      intro x y hx hy lt k j f1 f2 one two
      obtain ⟨_, a⟩ := taken x (moved.mem_iff.mp hx)
      obtain ⟨_, b⟩ := taken y (moved.mem_iff.mp hy)
      rw [a] at one
      rw [b] at two
      cases ok_inj one
      cases ok_inj two
      simpa using lt
    · simp at h

#print axioms unmoved
#print axioms sorted
end KeyedSort
