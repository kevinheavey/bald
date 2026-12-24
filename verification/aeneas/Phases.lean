import Straight

/-! Lists whose positions have phases: numbers that do not fall, and that neighbors share only if they fit together. -/
namespace Phases

/-- Phases below `m` for the elements that count. -/
def Phased {α : Type} (live : α → Prop) (fits : α → α → Prop) (m : Nat) (l : List α) : Prop :=
  ∃ phase : Nat → Nat, (∀ (i : Nat) x, l[i]? = some x → live x → phase i < m) ∧
    ∀ (i j : Nat) x y, i < j → l[i]? = some x → l[j]? = some y → live x → live y → phase i ≤ phase j ∧ (phase i = phase j → fits x y)

variable {α : Type} {live : α → Prop} {fits : α → α → Prop}

theorem Phased.append {m n : Nat} {a b : List α} (x : Phased live fits m a) (y : Phased live fits n b) : Phased live fits (m + n) (a ++ b) := by
  obtain ⟨p,lp,hp⟩ := x
  obtain ⟨q,lq,hq⟩ := y
  refine ⟨fun i => if i < a.length then p i else m + q (i - a.length),fun i x f l => ?_,fun i j x y lt f g l k => ?_⟩
  · by_cases h : i < a.length
    · rw [List.getElem?_append_left h] at f
      have := lp i x f l
      simp only [h,ite_true]; omega
    · rw [List.getElem?_append_right (by omega)] at f
      have := lq _ x f l
      simp only [h,ite_false]; omega
  · by_cases h : i < a.length
    · rw [List.getElem?_append_left h] at f
      by_cases h' : j < a.length
      · rw [List.getElem?_append_left h'] at g
        simp only [h,h',ite_true]
        exact hp i j x y lt f g l k
      · have := lp i x f l
        simp only [h,h',ite_true,ite_false]
        exact ⟨by omega,fun e => by omega⟩
    · have h' : ¬ j < a.length := by omega
      rw [List.getElem?_append_right (by omega)] at f g
      simp only [h,h',ite_false]
      obtain ⟨u,v⟩ := hq _ _ x y (by omega) f g l k
      exact ⟨by omega,fun e => v (by omega)⟩

/-- What fits together also fits together after a change of the elements. -/
theorem Phased.imp {live' : α → Prop} {fits' : α → α → Prop} {m : Nat} {l : List α} (p : Phased live fits m l)
    (h : ∀ x, live' x → live x) (k : ∀ x y, live' x → live' y → fits x y → fits' x y) : Phased live' fits' m l := by
  obtain ⟨phase,low,up⟩ := p
  exact ⟨phase,fun i x f a => low i x f (h x a),fun i j x y lt f g a b =>
    (up i j x y lt f g (h x a) (h y b)).imp id fun e same => k x y a b (e same)⟩

/-- Phases that depend only on the elements. -/
theorem of_pairwise {m : Nat} {l : List α} (level : α → Nat) (small : ∀ x ∈ l, live x → level x < m)
    (pairs : l.Pairwise fun x y => live x → live y → level x ≤ level y ∧ (level x = level y → fits x y)) : Phased live fits m l := by
  refine ⟨fun i => (l[i]?.map level).getD 0,fun i x f k => ?_,fun i j x y lt f g a b => ?_⟩
  · simp only [f,Option.map_some,Option.getD_some]
    exact small x (List.mem_of_getElem? f) k
  · simp only [f,g,Option.map_some,Option.getD_some]
    obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp f
    obtain ⟨v,rfl⟩ := List.getElem?_eq_some_iff.mp g
    exact List.pairwise_iff_getElem.mp pairs i j u v lt a b

/-- Elements that all fit together have one phase. -/
theorem single {l : List α} (all_ : ∀ x ∈ l, ∀ y ∈ l, fits x y) : Phased live fits 1 l :=
  of_pairwise (fun _ => 0) (fun _ _ _ => by decide) (List.pairwise_of_forall_mem_list fun x hx y hy _ _ => ⟨le_rfl,fun _ => all_ x hx y hy⟩)

end Phases
