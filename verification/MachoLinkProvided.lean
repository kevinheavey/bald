import MachoLinkInputs

/-! Which library a name comes from in the Lean linker, by all libraries that have it. -/
namespace MachoLink
open Std

/-- The libraries that have a name, one after the other. -/
def provided (known : Option Offered) (es : List Offered) : Option Offered := es.foldl (fun k e => some (Inputs.provide k e)) known

theorem folded (n : String) : ∀ (es : List (String × Offered)) (m : HashMap String Offered),
    (es.foldl (fun out (name,e) => out.insert name (Inputs.provide out[name]? e)) m)[n]? = provided m[n]? ((es.filter (·.1 == n)).map (·.2))
  | [], _ => rfl
  | (k,e) :: es, m => by
    rw [List.foldl_cons,folded n es]
    by_cases h : k = n
    · subst h; simp [provided]
    · simp [h,HashMap.getElem?_insert]

/-- **Where a name comes from.** -/
theorem offered_is (x : Inputs) (loader : List (String × Offered)) (n : String) :
    (x.offered loader)[n]? = provided (HashMap.ofList loader)[n]? ((x.exports.filter (·.1 == n)).map (·.2)) := folded n _ _

/-- A library after others replaces only a weak one. -/
theorem provided_known : ∀ (es : List Offered) (k : Offered), provided (some k) es = if k.provider.weak then (es.find? fun e => !e.provider.weak).or (some k) else some k
  | [], k => by simp [provided]
  | e :: es, k => by
    change provided (some (Inputs.provide (some k) e)) es = _
    rw [provided_known]
    unfold Inputs.provide
    cases a : k.provider.weak <;> cases b : e.provider.weak <;> simp [a,b]

/-- That is the first library in which the name isn't weak, and otherwise the first one. -/
theorem provided_first (es : List Offered) : provided none es = (es.find? fun e => !e.provider.weak).or es.head? := by
  cases es with
  | nil => rfl
  | cons e es =>
    change provided (some e) es = _
    rw [provided_known]
    cases a : e.provider.weak <;> simp [a]

/-- **Apple's order.** The exports go by the position at which a library is searched. -/
theorem exports_sorted {x : Inputs} {rules : Rules} (last : rules.passedLast = true) : (x.arrange rules).exports.Pairwise fun a b => a.2.position ≤ b.2.position := by
  have order : (x.arrange rules).linked.toList.Pairwise fun a b => a.position ≤ b.position := by
    unfold Inputs.arrange
    simp only [last,Bool.not_true,Bool.false_eq_true,ite_false]
    refine List.pairwise_map.mpr ((List.pairwise_mergeSort (fun a b c h k => ?_) (fun a b => ?_) _).imp fun {a b} h => ?_)
    all_goals simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at *; omega
  unfold Inputs.exports
  refine List.pairwise_flatMap.mpr ⟨fun y _ => List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => Nat.le_refl _),?_⟩
  have order : ((x.arrange rules).linked.toList.zipIdx.map (·.1)).Pairwise fun a b => a.position ≤ b.position := by rw [List.zipIdx_map_fst]; exact order
  refine (List.pairwise_map.mp order).imp fun {a b} h c hc d hd => ?_
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hd
  exact h

#print axioms offered_is
#print axioms exports_sorted
#print axioms provided_first
end MachoLink
