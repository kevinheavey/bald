import StableLists

/-! Blocks of equal items sort as the items do. -/
namespace StableLists
variable {T K : Type} {c : K → K → Ordering} [Std.TransCmp c]

instance on_key {T K : Type} {c : K → K → Ordering} [Std.TransCmp c] (k : T → K) : Std.TransCmp fun a b => c (k a) (k b) where
  eq_swap := Std.OrientedCmp.eq_swap (cmp := c)
  isLE_trans := Std.TransCmp.isLE_trans (cmp := c)

/-- **A stable sort of whole blocks** sorts their items stably, if those of a block have its key. -/
theorem sorted_blocks (key : T → K) {blocks : List (K × List T)} (uniform : ∀ b ∈ blocks, ∀ x ∈ b.2, key x = b.1) :
    (sorted (fun a b => c a.1 b.1) blocks).flatMap (·.2) = sorted (fun a b => c (key a) (key b)) (blocks.flatMap (·.2)) := by
  have moved := perm (cmp := fun a b : K × List T => c a.1 b.1) blocks
  have inside : ∀ b ∈ sorted (fun a b : K × List T => c a.1 b.1) blocks, ∀ x ∈ b.2, key x = b.1 := fun b m => uniform b (moved.mem_iff.mp m)
  have order_ := ordered (cmp := fun a b : K × List T => c a.1 b.1) blocks
  -- The items like `x` are those of the blocks like it.
  have pick : ∀ (x : T) (l : List (K × List T)), (∀ b ∈ l, ∀ x ∈ b.2, key x = b.1) → (l.flatMap (·.2)).filter (fun y => c (key x) (key y) == .eq) = (l.filter fun b => c (key x) b.1 == .eq).flatMap (·.2) := by
    intro x l
    induction l with
    | nil => intro _; rfl
    | cons b l ih =>
      intro u
      have one : b.2.filter (fun y => c (key x) (key y) == .eq) = if c (key x) b.1 == .eq then b.2 else [] := by
        rw [List.filter_congr fun y m => by rw [u b (by simp) y m]]
        cases c (key x) b.1 == .eq <;> simp
      rw [List.flatMap_cons,List.filter_append,one,ih fun b m => u b (by simp [m]),List.filter_cons]
      split <;> simp
  refine unique ?_ (ordered _) ((moved.flatMap_right _).trans (perm _).symm) fun x => ?_
  · generalize sorted (fun a b : K × List T => c a.1 b.1) blocks = l at inside order_
    induction l with
    | nil => exact .nil
    | cons b l ih =>
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp order_
      rw [List.flatMap_cons]
      refine List.pairwise_append.mpr ⟨?_,ih (fun b m => inside b (by simp [m])) rest,fun x mx y my => ?_⟩
      · refine List.pairwise_iff_getElem.mpr fun i j hi hj _ => ?_
        rw [inside b (by simp) _ (List.getElem_mem hi),inside b (by simp) _ (List.getElem_mem hj),Std.ReflCmp.compare_self (cmp := c)]; rfl
      · obtain ⟨d,md,my⟩ := List.mem_flatMap.mp my
        rw [inside b (by simp) x mx,inside d (by simp [md]) y my]
        exact first d md
  · refine Eq.trans ?_ (ties (cmp := fun a b => c (key a) (key b)) _ x).symm
    rw [pick x _ inside,pick x _ uniform]
    exact congrArg _ (ties (cmp := fun a b : K × List T => c a.1 b.1) blocks (key x,[]))

#print axioms sorted_blocks
end StableLists
