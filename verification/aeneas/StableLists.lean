import ParLaws
import Mathlib.Data.List.Sort

/-! What a stable sort does with parts of a list, and after another stable sort. -/
open Aeneas Aeneas.Std Result bald_par
namespace StableLists
variable {T : Type} (cmp : T → T → Ordering)

/-- A stable sort. -/
def sorted (l : List T) : List T := l.mergeSort fun a b => (cmp a b).isLE

variable [Std.TransCmp cmp] {cmp}

private theorem goes (a b c : T) (h : (cmp a b).isLE = true) (k : (cmp b c).isLE = true) : (cmp a c).isLE = true := Std.TransCmp.isLE_trans h k

private theorem some_way (a b : T) : ((cmp a b).isLE || (cmp b a).isLE) = true := by
  rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a)]
  cases cmp a b <;> rfl

omit [Std.TransCmp cmp] in
theorem perm (l : List T) : (sorted cmp l).Perm l := List.mergeSort_perm _ _

theorem ordered (l : List T) : (sorted cmp l).Pairwise fun a b => (cmp a b).isLE = true := List.pairwise_mergeSort goes some_way l

omit [Std.TransCmp cmp] in
private theorem same_is (a b : T) : (cmp a b == .eq) = true ↔ cmp a b = .eq := by simp

/-- Those that compare as equal keep their order. -/
theorem ties (l : List T) (x : T) : (sorted cmp l).filter (fun y => cmp x y == .eq) = l.filter fun y => cmp x y == .eq := by
  have sub : (l.filter fun y => cmp x y == .eq).Sublist (sorted cmp l) := by
    refine List.sublist_mergeSort goes some_way ?_ List.filter_sublist
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    have a := (same_is _ _).mp (List.mem_filter.mp (List.getElem_mem hi)).2
    have b := (same_is _ _).mp (List.mem_filter.mp (List.getElem_mem hj)).2
    rw [← Std.TransCmp.congr_left a,b]; rfl
  have more := sub.filter fun y => cmp x y == .eq
  rw [List.filter_filter] at more
  simp only [Bool.and_self] at more
  exact (more.eq_of_length ((perm l).filter _).length_eq.symm).symm

/-- **There is only one stable order.** -/
theorem unique : ∀ {v w : List T}, v.Pairwise (fun a b => (cmp a b).isLE = true) → w.Pairwise (fun a b => (cmp a b).isLE = true) → v.Perm w →
    (∀ x, v.filter (fun y => cmp x y == .eq) = w.filter fun y => cmp x y == .eq) → v = w
  | [], w, _, _, p, _ => (List.nil_perm.mp p).symm
  | a :: v, [], _, _, p, _ => absurd p.length_eq (by simp)
  | a :: v, b :: w, hv, hw, p, h => by
    have ab : (cmp a b).isLE = true := by
      rcases List.mem_cons.mp (p.mem_iff.mpr (List.mem_cons_self (a := b))) with e | m
      · subst e; rw [Std.ReflCmp.compare_self (cmp := cmp)]; rfl
      · exact (List.pairwise_cons.mp hv).1 b m
    have ba : (cmp b a).isLE = true := by
      rcases List.mem_cons.mp (p.mem_iff.mp (List.mem_cons_self (a := a))) with e | m
      · subst e; rw [Std.ReflCmp.compare_self (cmp := cmp)]; rfl
      · exact (List.pairwise_cons.mp hw).1 a m
    have eq : cmp a b = .eq := by
      rw [Std.OrientedCmp.eq_swap (cmp := cmp)] at ba
      cases e : cmp a b <;> rw [e] at ab ba <;> simp_all
    have one := h a
    rw [List.filter_cons_of_pos (by simp [Std.ReflCmp.compare_self (cmp := cmp)]),List.filter_cons_of_pos (by simp [eq])] at one
    obtain ⟨rfl,_⟩ := List.cons.inj one
    rw [unique (List.pairwise_cons.mp hv).2 (List.pairwise_cons.mp hw).2 (List.Perm.cons_inv p) fun x => ?_]
    have := h x
    rw [List.filter_cons,List.filter_cons] at this
    split at this
    · exact (List.cons.inj this).2
    · exact this

/-- Two parts sort apart, if all of one comes first. -/
theorem sorted_append {xs ys : List T} (apart : ∀ x ∈ xs, ∀ y ∈ ys, cmp x y = .lt) : sorted cmp (xs++ys) = sorted cmp xs ++ sorted cmp ys := by
  refine unique (ordered _) ?_ ((perm _).trans ((perm xs).append (perm ys)).symm) fun x => ?_
  · refine List.pairwise_append.mpr ⟨ordered _,ordered _,fun a ma b mb => ?_⟩
    rw [apart a ((perm _).mem_iff.mp ma) b ((perm _).mem_iff.mp mb)]; rfl
  · rw [ties,List.filter_append,List.filter_append,ties,ties]

/-- **A stable sort undoes nothing of a coarser one before it.** -/
theorem sorted_again {first : T → T → Ordering} [Std.TransCmp first] (coarse : ∀ a b, cmp a b = .eq → first a b = .eq) (l : List T) :
    sorted cmp (sorted first l) = sorted cmp l := by
  refine unique (ordered _) (ordered _) ((perm _).trans ((perm _).trans (perm l).symm)) fun x => ?_
  rw [ties,ties]
  have : ∀ l : List T, (l.filter fun y => cmp x y == .eq) = (l.filter fun y => first x y == .eq).filter fun y => cmp x y == .eq := fun l => by
    rw [List.filter_filter]
    refine List.filter_congr fun y _ => ?_
    cases h : cmp x y == .eq with
    | false => rfl
    | true => simp [coarse x y ((same_is _ _).mp h)]
  rw [this (sorted first l),ties,← this]

omit [Std.TransCmp cmp] in
/-- What is in order stays as it is. -/
theorem sorted_same {l : List T} (h : l.Pairwise fun a b => (cmp a b).isLE = true) : sorted cmp l = l := List.mergeSort_of_pairwise h

/-- Rust's stable sorts are this one. -/
theorem stable_ok {c : T → T → Result Ordering} {s : Slice T} (h : ∀ a ∈ s.val, ∀ b ∈ s.val, c a b = ok (cmp a b)) :
    ∃ out, sort.stable c s = ok out ∧ out.val = sorted cmp s.val := by
  obtain ⟨out,run,is⟩ := ParLaws.stable_ok (cmp := c) (s := s) (below := fun a b => cmp a b == .lt)
    ⟨fun a ma b mb => ⟨_,h a ma b mb,by simp⟩,
      fun a _ b _ lt => by
        have lt : cmp a b = .lt := by simpa using lt
        dsimp only
        rw [Std.OrientedCmp.eq_swap (cmp := cmp),lt]; rfl,
      fun a _ b _ c _ x y => by
        have le : ∀ a b, (cmp b a == .lt) = false ↔ (cmp a b).isLE = true := fun a b => by
          rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a)]
          cases cmp a b <;> simp
        rw [le] at x y ⊢
        exact goes _ _ _ x y⟩
  refine ⟨out,run,is.trans (ParLaws.mergeSort_congr _ _ _ fun a _ b _ => ?_)⟩
  rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a)]
  cases cmp a b <;> rfl

/-- The same, if it returns. -/
theorem stable_run {c : T → T → Result Ordering} {s : Slice T} (h : ∀ a ∈ s.val, ∀ b ∈ s.val, c a b = ok (cmp a b)) :
    ∀ out, sort.stable c s = ok out → out.val = sorted cmp s.val := by
  intro out run
  obtain ⟨out',run',is⟩ := stable_ok h
  obtain rfl : out = out' := by simpa using run.symm.trans run'
  exact is

/-- The same for a sort by keys, if it returns. -/
theorem by_key {K F : Type} {ord : core.cmp.Ord K} {key : core.ops.function.Fn F T K} {par : Par} {s : Slice T} {f : F} {k : T → K} {c : K → K → Ordering}
    [Std.TransCmp fun a b => c (k a) (k b)] (pure_ : ∀ a ∈ s.val, key.call f a = ok (k a)) (keys : ∀ x y, ord.cmp x y = ok (c x y)) :
    ∀ out, Par.sort_by_key ord key par s f = ok out → out.val = sorted (fun a b => c (k a) (k b)) s.val := by
  intro out run
  obtain ⟨out',run',is⟩ := stable_ok (cmp := fun a b => c (k a) (k b)) (c := sort.keyed ord key f) (s := s) fun a ma b mb => by
    simp [sort.keyed,pure_ a ma,pure_ b mb,keys]
  obtain rfl : out = out' := by simpa [Par.sort_by_key] using run.symm.trans run'
  exact is

#print axioms sorted_append
#print axioms sorted_again
#print axioms stable_ok
#print axioms by_key
end StableLists
