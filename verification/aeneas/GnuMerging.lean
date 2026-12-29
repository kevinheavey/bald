import PeLinkMergingFacts
import Mathlib.Data.String.Basic
import Mathlib.Order.Prod.Lex.Basic

/-! What GNU ld's rules in PeLinkMerging leave for one name: its requests in order, joined one after another. -/
namespace GnuMerging
open PeLink.Link

/-! ## Order -/

/-- The order of GNU ld's list, as a value to compare. -/
def rank (w : Wish) : Lex (String × Lex (String × Nat)) := toLex (w.name,toLex (w.target,w.key.2.2))

theorem upTo_iff (p r : Wish) : p.upTo r = true ↔ rank p ≤ rank r := by
  simp only [Wish.upTo,rank,Prod.Lex.toLex_le_toLex,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]

theorem rank_key {p r : Wish} : rank p = rank r ↔ p.key = r.key := by
  simp [rank,Wish.key]

/-! ## The first request for each key -/

variable {α β κ μ : Type} [DecidableEq κ] [DecidableEq μ]

/-- Those with a key that none has before. -/
def fresh (key : α → κ) (seen : List κ) : List α → List α
  | [] => []
  | a :: l => if key a ∈ seen then fresh key seen l else a :: fresh key (key a :: seen) l

theorem fresh_cons (key : α → κ) (seen : List κ) (a : α) (l : List α) :
    fresh key seen (a :: l) = if key a ∈ seen then fresh key seen l else a :: fresh key (key a :: seen) l := rfl

theorem firsts_eq (view : α → Wish) (l : List α) : ∀ seen, fresh (fun a => (view a).key) seen l = (firsts view l).filter fun a => decide ((view a).key ∉ seen) := by
  induction l with
  | nil => intro seen; rfl
  | cons a l ih =>
    intro seen
    unfold fresh firsts
    by_cases mem : (view a).key ∈ seen
    · rw [ite_eq_left mem,ih,List.filter_cons_of_neg (by simpa using mem),List.filter_filter]
      refine List.filter_congr fun b _ => ?_
      by_cases eq : (view b).key = (view a).key
      · simp [eq,mem]
      · simp [eq]
    · rw [ite_eq_right mem,ih,List.filter_cons_of_pos (by simpa using mem),List.filter_filter]
      congr 1
      refine List.filter_congr fun b _ => ?_
      by_cases eq : (view b).key = (view a).key <;> simp [eq]

theorem fresh_firsts (view : α → Wish) (l : List α) : fresh (fun a => (view a).key) [] l = firsts view l := by
  rw [firsts_eq]
  simp

theorem fresh_mem {key : α → κ} {a : α} {l : List α} : ∀ {seen}, a ∈ fresh key seen l → a ∈ l ∧ key a ∉ seen := by
  induction l with
  | nil => intro _ h; cases h
  | cons b l ih =>
    intro seen h
    unfold fresh at h
    split at h
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩
    · rename_i no
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨by simp,no⟩
      · exact ⟨List.mem_cons_of_mem _ (ih h).1,fun mem => (ih h).2 (List.mem_cons_of_mem _ mem)⟩

theorem fresh_apart {key : α → κ} {l : List α} : ∀ {seen}, (fresh key seen l).Pairwise fun a b => key a ≠ key b := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    intro seen
    unfold fresh
    split
    · exact ih
    · exact List.pairwise_cons.mpr ⟨fun b mem eq => (fresh_mem mem).2 (by simp [eq]),ih⟩

/-- Other keys that say the same leave the same. -/
theorem fresh_map {key : α → κ} {key' : β → μ} (f : α → β) (l : List α) : ∀ {seen seen'},
    (∀ a ∈ l, ∀ b ∈ l, key a = key b ↔ key' (f a) = key' (f b)) → (∀ a ∈ l, key a ∈ seen ↔ key' (f a) ∈ seen') →
    (fresh key seen l).map f = fresh key' seen' (l.map f) := by
  induction l with
  | nil => intros; rfl
  | cons a l ih =>
    intro seen seen' alike start
    rw [List.map_cons]
    unfold fresh
    have rest := fun a ma b mb => alike a (List.mem_cons_of_mem _ ma) b (List.mem_cons_of_mem _ mb)
    by_cases mem : key a ∈ seen
    · rw [ite_eq_left mem,ite_eq_left ((start a (by simp)).mp mem)]
      exact ih rest fun b mb => start b (List.mem_cons_of_mem _ mb)
    · rw [ite_eq_right mem,ite_eq_right fun h => mem ((start a (by simp)).mpr h),List.map_cons]
      congr 1
      refine ih rest fun b mb => ?_
      rw [List.mem_cons,List.mem_cons,start b (List.mem_cons_of_mem _ mb),alike b (List.mem_cons_of_mem _ mb) a (by simp)]

/-- Repeats next to each other can go before. -/
def adjacent (key : α → κ) (last : α) : List α → List α
  | [] => []
  | a :: l => if key a = key last then adjacent key last l else a :: adjacent key a l

theorem fresh_adjacent {key : α → κ} (l : List α) : ∀ {seen last}, key last ∈ seen → fresh key seen (adjacent key last l) = fresh key seen l := by
  induction l with
  | nil => intros; rfl
  | cons a l ih =>
    intro seen last mem
    unfold adjacent
    by_cases eq : key a = key last
    · rw [ite_eq_left eq,ih mem]
      conv => rhs; unfold fresh
      rw [ite_eq_left (eq ▸ mem)]
    · rw [ite_eq_right eq]
      unfold fresh
      by_cases there : key a ∈ seen
      · rw [ite_eq_left there,ite_eq_left there,ih there]
      · rw [ite_eq_right there,ite_eq_right there,ih (by simp)]

/-! ## Joining -/

/-- One more request for the name that `s` has. -/
def joining (join : α → α → α) (s : Option α) (a : α) : Option α := match s with
  | none => some a
  | some b => some (join b a)

theorem joining_map {join : α → α → α} {join' : β → β → β} (f : α → β) (same : ∀ a b, f (join a b) = join' (f a) (f b)) (l : List α) : ∀ s : Option α,
    (l.foldl (joining join) s).map f = (l.map f).foldl (joining join') (s.map f) := by
  induction l with
  | nil => intro s; rfl
  | cons a l ih =>
    intro s
    rw [List.foldl_cons,List.map_cons,List.foldl_cons,ih]
    cases s <;> simp [joining,same]

theorem steps (view : α → Wish) (join : α → α → α) (named : ∀ a b, (view (join a b)).name = (view a).name) {l : List α} : ∀ {out : List α},
    l.Pairwise (fun a b => (view a).name ≤ (view b).name) → out.Pairwise (fun a b => (view b).name < (view a).name) →
    (∀ b ∈ out, ∀ a ∈ l, (view b).name ≤ (view a).name) →
    (l.foldl (step view join) out).Pairwise (fun a b => (view b).name < (view a).name) ∧ ∀ n, standing view n (l.foldl (step view join) out) =
      (l.filter fun a => (view a).name == n).foldl (joining join) (standing view n out) := by
  induction l with
  | nil => exact fun _ h _ => ⟨h,fun _ => rfl⟩
  | cons a l ih =>
    intro out order down below
    have ⟨first,rest⟩ := List.pairwise_cons.mp order
    have next : (step view join out a).Pairwise (fun a b => (view b).name < (view a).name) ∧
        (∀ b ∈ step view join out a, (view b).name ≤ (view a).name) ∧
        ∀ n, standing view n (step view join out a) = if (view a).name = n then joining join (standing view n out) a else standing view n out := by
      cases out with
      | nil =>
        refine ⟨by simp [step],by simp [step],fun n => ?_⟩
        by_cases eq : (view a).name = n <;> simp [step,standing,joining,eq]
      | cons b out =>
        have ⟨head,tail⟩ := List.pairwise_cons.mp down
        have least := below b (by simp) a (by simp)
        by_cases eq : (view b).name = (view a).name
        · have : step view join (b :: out) a = join b a :: out := by simp [step,eq]
          rw [this]
          refine ⟨List.pairwise_cons.mpr ⟨fun c mem => by rw [named]; exact head c mem,tail⟩,?_,fun n => ?_⟩
          · intro c mem
            rcases List.mem_cons.mp mem with rfl | mem
            · rw [named]; exact least
            · exact ((head c mem).trans_le least).le
          · by_cases is : (view a).name = n
            · simp [standing,named,eq,is,joining]
            · simp [standing,named,eq,is]
        · have : step view join (b :: out) a = a :: b :: out := by simp [step,eq]
          rw [this]
          have less := lt_of_le_of_ne least eq
          have all : ∀ c ∈ b :: out, (view c).name < (view a).name := by
            intro c mem
            rcases List.mem_cons.mp mem with rfl | mem
            · exact less
            · exact (head c mem).trans less
          refine ⟨List.pairwise_cons.mpr ⟨all,down⟩,?_,fun n => ?_⟩
          · intro c mem
            rcases List.mem_cons.mp mem with rfl | mem
            · exact le_rfl
            · exact (all c mem).le
          · by_cases is : (view a).name = n
            · have none_ : standing view n (b :: out) = none := by
                refine List.find?_eq_none.mpr fun c mem => ?_
                have := (all c mem).ne
                simpa [is] using this
              rw [none_]
              simp [standing,is,joining]
            · simp [standing,is]
    obtain ⟨one,two,three⟩ := next
    obtain ⟨four,five⟩ := ih rest one fun b mb c mc => (two b mb).trans (first c mc)
    refine ⟨four,fun n => ?_⟩
    rw [List.foldl_cons,five,three]
    by_cases eq : (view a).name = n
    · simp [eq]
    · simp [eq]

/-- The requests as GNU ld's list has them. -/
def queue (view : α → Wish) (all : List α) : List α :=
  (firsts view ((all.partition fun a => (view a).directive).2 ++ (all.partition fun a => (view a).directive).1)).mergeSort fun a b => (view a).upTo (view b)

theorem queue_order (view : α → Wish) (all : List α) : (queue view all).Pairwise fun a b => rank (view a) ≤ rank (view b) := by
  have := List.pairwise_mergeSort (le := fun a b => (view a).upTo (view b))
    (fun a b c h k => (upTo_iff _ _).mpr (((upTo_iff _ _).mp h).trans ((upTo_iff _ _).mp k)))
    (fun a b => by
      rcases le_total (rank (view a)) (rank (view b)) with h | h
      · simp [(upTo_iff _ _).mpr h]
      · simp [(upTo_iff _ _).mpr h])
    (firsts view ((all.partition fun a => (view a).directive).2 ++ (all.partition fun a => (view a).directive).1))
  exact this.imp fun h => (upTo_iff _ _).mp h

/-- **What GNU ld's rules leave for a name.** -/
theorem gnu_standing (view : α → Wish) (join : α → Wish → α) (named : ∀ a w, w.name = (view a).name → (view (join a w)).name = (view a).name) (all : List α) :
    Single view (mergeGnu view join all).chosen ∧ ∀ n, standing view n (mergeGnu view join all).chosen =
      ((queue view all).filter fun a => (view a).name == n).foldl (joining fun a b => join a ((view a).joined (view b))) none := by
  have order := (queue_order view all).imp (S := fun a b => (view a).name ≤ (view b).name) fun {a b} h => by
    rcases Prod.Lex.toLex_le_toLex.mp h with h | h
    · exact h.le
    · exact h.1.le
  obtain ⟨down,has⟩ := steps view (fun a b => join a ((view a).joined (view b))) (fun a b => named _ _ rfl) order .nil (by simp)
  have made : (mergeGnu view join all).chosen = ((queue view all).foldl (step view fun a b => join a ((view a).joined (view b))) []).reverse := rfl
  have single : Single view (mergeGnu view join all).chosen := by
    rw [made]
    exact List.pairwise_reverse.mpr (down.imp fun h => h.ne)
  refine ⟨single,fun n => ?_⟩
  have empty : standing view n ([] : List α) = none := rfl
  rw [← empty,← has n]
  have single' : Single view ((queue view all).foldl (step view fun a b => join a ((view a).joined (view b))) []) := down.imp fun h => h.ne'
  refine Option.ext fun a => ?_
  rw [standing_iff _ single,standing_iff _ single',made,List.mem_reverse]

#print axioms gnu_standing
#print axioms fresh_map
end GnuMerging
