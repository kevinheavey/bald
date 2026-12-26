import ShortSelect
import SystemLinkLazyProofs

/-! A deferred archive member cannot be pulled later by repeating
a name we were already looking for when that member arrived. -/
namespace Short.Ahead
open SystemLink.Lazy

def Safe (a : List Name) (z : Search) :=
  ∀ m ∈ z.2, ∀ y ∈ m.1.symbols, y.bind ≠ 0 → y.place ≠ 0 → y.name ∈ a →
    missing [y.name] z.1 y.name = false

theorem safe_push {a : List Name} {x : Inputs} {p : Pool} (h : Safe a (x,p)) (o : Object) : Safe a (x.push o,p) := by
  intro m hm y hy b pl ha
  have old := h m hm y hy b pl ha
  simp only [missing,List.contains_iff_mem.mpr (List.mem_singleton_self _),Bool.true_or,Bool.true_and] at old ⊢
  apply Bool.eq_false_iff.mpr
  intro yes
  apply Bool.eq_false_iff.mp old
  rw [List.all_eq_true] at yes ⊢
  intro i hi
  have lt := List.mem_range.mp hi
  have before : ∀ j < x.size, (x.push o)[j]! = x[j]! := fun j hj => by
    rw [getElem!_pos _ j (by simp; omega),getElem!_pos x j hj,Array.getElem_push_lt hj]
  have gone (n : Nat) : dropped (x.push o) i n = dropped x i n := by
    have seen (g : List Nat × List Nat) :
        ((List.range i).any fun j => (x.push o)[j]!.groups.any (·.1 == g.1)) =
        ((List.range i).any fun j => x[j]!.groups.any (·.1 == g.1)) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true,List.mem_range]
      exact exists_congr fun j => and_congr_right fun _ => by rw [before j (by omega)]
    simp only [dropped,before i lt,seen]
  have now := yes i (List.mem_range.mpr (by simp; omega))
  simpa only [before i lt,strength,gone] using now

theorem safe_fetch {a : List Name} {z : Search} (h : Safe a z) (k : Nat) (ns : List Name) :
    Safe a (fetch k z ns) := by
  induction k generalizing z ns with
  | zero => exact h
  | succ k ih =>
    rcases z with ⟨x,p⟩
    cases ns with
    | nil => exact h
    | cons n ns =>
      rw [fetch]
      split
      · exact ih h _
      next i found =>
        dsimp only
        split
        · exact ih h _
        apply ih
        intro m hm y hy b pl ha
        obtain ⟨lt,_,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
        have pushed := safe_push h p[i]!.1
        obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hm
        dsimp only at hy
        rw [List.getElem_set] at hy
        split at hy
        · rw [getElem!_pos p i lt] at hy
          exact pushed _ (List.getElem_mem lt) y hy b pl ha
        · exact pushed _ (List.getElem_mem _) y hy b pl ha

theorem redundant {a : List Name} {z : Search} (h : Safe a z) (k : Nat) {ns : List Name}
    (sub : ns ⊆ a) : fetch k z ns = z := by
  induction k generalizing ns with
  | zero => rfl
  | succ k ih =>
    rcases z with ⟨x,p⟩
    cases ns with
    | nil => rfl
    | cons n ns =>
      have tail := ih (ns := ns) (fun _ hm => sub (List.mem_cons_of_mem _ hm))
      rw [fetch]
      split
      · exact tail
      next i found =>
        obtain ⟨lt,hit,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
        simp only [Array.any_eq_true',Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hit
        obtain ⟨y,hy,⟨rfl,b⟩,pl⟩ := hit
        have no := h _ (List.getElem_mem lt) y hy b pl (sub List.mem_cons_self)
        simp only [no,Bool.not_false,Bool.or_true,ite_true,tail]

theorem split_queue {s t : State} {ns xs ys : List String} (h : Pulls s ns t) (eq : ns = xs ++ ys) :
    ∃ u, Pulls s xs u ∧ Pulls u ys t := by
  induction h generalizing xs with
  | done =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨_,.done _,.done _⟩
  | pass no rest ih =>
    cases xs with
    | nil => rw [List.nil_append] at eq; subst ys; exact ⟨_,.done _,.pass no rest⟩
    | cons x xs =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      obtain ⟨u,b,c⟩ := ih e
      exact ⟨u,.pass no b,c⟩
  | @take _ _ _ _ _ _ d some_ loaded rest ih =>
    cases xs with
    | nil => rw [List.nil_append] at eq; subst ys; exact ⟨_,.done _,.take some_ loaded rest⟩
    | cons x xs =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      obtain ⟨u,b,c⟩ := ih (xs := mentions d ++ xs) (by rw [e,List.append_assoc]; rfl)
      exact ⟨u,.take some_ loaded b,c⟩

end Short.Ahead
