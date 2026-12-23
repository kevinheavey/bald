import Straight

/-! Windows of a buffer, each a start and an end, in order and apart, and the gaps that they leave. -/
open Aeneas Aeneas.Std Result
namespace WindowGaps

abbrev Windows := List (Nat × Nat)

/-- The windows are in order and apart, start at or after `at_`, and end by `len`. -/
def Ordered (len : Nat) : Nat → Windows → Prop
  | at_, [] => at_ ≤ len
  | at_, w :: l => at_ ≤ w.1 ∧ w.1 ≤ w.2 ∧ Ordered len w.2 l

/-- Byte `i` lies in a window. -/
def Inside (l : Windows) (i : Nat) : Prop := ∃ w ∈ l, w.1 ≤ i ∧ i < w.2

/-- The nonempty ranges between windows, from `at_` to `len`. -/
def gaps (len : Nat) : Nat → Windows → Windows
  | at_, [] => if at_ < len then [(at_,len)] else []
  | at_, w :: l => if at_ < w.1 then (at_,w.1) :: gaps len w.2 l else gaps len w.2 l

theorem ordered_le {len at_ : Nat} {l : Windows} (h : Ordered len at_ l) : at_ ≤ len := by
  induction l generalizing at_ with
  | nil => exact h
  | cons w l ih => obtain ⟨a,b,c⟩ := h; have := ih c; omega

theorem inside_ge {len at_ i : Nat} {l : Windows} (h : Ordered len at_ l) (i_ : Inside l i) : at_ ≤ i ∧ i < len := by
  induction l generalizing at_ with
  | nil => obtain ⟨_,m,_⟩ := i_; simp at m
  | cons w l ih =>
    obtain ⟨a,b,c⟩ := h
    obtain ⟨v,m,lo,hi⟩ := i_
    rcases List.mem_cons.mp m with rfl | m
    · have := ordered_le c; omega
    · have := ih c ⟨v,m,lo,hi⟩; omega

/-- The gaps cover exactly the bytes outside the windows. -/
theorem gaps_exact {len at_ i : Nat} {l : Windows} (h : Ordered len at_ l) (lo : at_ ≤ i) (hi : i < len) :
    Inside (gaps len at_ l) i ↔ ¬ Inside l i := by
  induction l generalizing at_ with
  | nil => simp [gaps,Inside,show at_ < len by omega]; omega
  | cons w l ih =>
    obtain ⟨a,b,c⟩ := h
    have split : Inside (w :: l) i ↔ (w.1 ≤ i ∧ i < w.2) ∨ Inside l i := by simp [Inside]
    have tail : i < w.2 → ¬ Inside (gaps len w.2 l) i := by
      clear ih split
      intro lt
      have base : ∀ (l : Windows) (a : Nat), Ordered len a l → Inside (gaps len a l) i → a ≤ i := by
        intro l
        induction l with
        | nil => intro a _ ⟨v,m,x,_⟩; simp only [gaps] at m; split at m <;> simp at m; subst m; exact x
        | cons w l ih =>
          intro a ⟨p,q,r⟩ ⟨v,m,x,y⟩
          have next (m : v ∈ gaps len w.2 l) : a ≤ i := by have := ih _ r ⟨v,m,x,y⟩; omega
          simp only [gaps] at m
          split at m
          · rcases List.mem_cons.mp m with rfl | m
            · exact x
            · exact next m
          · exact next m
      intro h; have := base _ _ c h; omega
    have head : Inside (gaps len at_ (w :: l)) i ↔ (at_ ≤ i ∧ i < w.1) ∨ Inside (gaps len w.2 l) i := by
      simp only [gaps]
      by_cases d : at_ < w.1
      · rw [ite_eq_left d]; simp [Inside]
      · rw [ite_eq_right d]; exact ⟨.inr,fun h => h.resolve_left (by omega)⟩
    rw [split,head]
    by_cases d : i < w.2
    · have := tail d
      have none_ : ¬ Inside l i := fun h => by have := inside_ge c h; omega
      simp only [this,none_,or_false]; omega
    · rw [ih c (by omega)]
      constructor
      · rintro (h | h)
        · omega
        · rintro (g | g)
          · omega
          · exact h g
      · exact fun h => .inr fun g => h (.inr g)

/-- A final empty window at `len` closes the last gap, so that no gap follows it. -/
theorem closed {len at_ : Nat} {l : Windows} (h : Ordered len at_ l) :
    Ordered len at_ (l ++ [(len,len)]) ∧ gaps len at_ (l ++ [(len,len)]) = gaps len at_ l := by
  induction l generalizing at_ with
  | nil => exact ⟨⟨h,le_refl _,le_refl len⟩,by simp [gaps]⟩
  | cons w l ih =>
    obtain ⟨a,b,c⟩ := h
    obtain ⟨o,g⟩ := ih c
    exact ⟨⟨a,b,o⟩,by simp only [List.cons_append,gaps,g]⟩

theorem slice_eq {A : Type} (x y : List A) (a b : Nat) : x.slice a b = y.slice a b ↔ ∀ i, a ≤ i → i < b → x[i]? = y[i]? := by
  simp only [List.slice]
  constructor
  · intro h i lo hi
    have := congrArg (·[i - a]?) h
    simpa [List.getElem?_take,show i - a < b - a by omega,show a + (i - a) = i by omega] using this
  · intro h
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take,List.getElem?_drop]
    split
    · exact h _ (by omega) (by omega)
    · rfl

/-- No gap differs exactly if every byte outside the windows is the same. -/
theorem same_bytes {A : Type} [DecidableEq A] {len : Nat} {l : Windows} (h : Ordered len 0 l) (x y : List A) :
    (gaps len 0 l).filter (fun g => decide (x.slice g.1 g.2 ≠ y.slice g.1 g.2)) = [] ↔ ∀ i, i < len → ¬ Inside l i → x[i]? = y[i]? := by
  rw [List.filter_eq_nil_iff]
  simp only [decide_eq_true_eq,not_not,slice_eq]
  constructor
  · intro all i hi out
    obtain ⟨g,m,lo,hi⟩ := (gaps_exact h (Nat.zero_le i) hi).mpr out
    exact all g m i lo hi
  · intro all g m i lo hi
    have inside : Inside (gaps len 0 l) i := ⟨g,m,lo,hi⟩
    have top : ∀ (l : Windows) (a : Nat), Ordered len a l → ∀ g ∈ gaps len a l, g.2 ≤ len := by
      intro l
      induction l with
      | nil => intro a _ g m; simp only [gaps] at m; split at m <;> simp at m; subst m; exact le_refl _
      | cons w l ih =>
        intro a ⟨p,q,r⟩ g m
        simp only [gaps] at m
        have := ordered_le r
        split at m
        · rcases List.mem_cons.mp m with rfl | m
          · dsimp only; omega
          · exact ih _ r g m
        · exact ih _ r g m
    have small : i < len := by have := top l 0 h g m; omega
    exact all i small ((gaps_exact h (Nat.zero_le i) small).mp inside)

/-! Walking windows by index. The generated window type differs between crates, so `num` reads one. -/

open core.iter.traits.iterator

/-- Calling `call` with an index gives that window. -/
def Gives {F W : Type} (call : core.ops.function.FnMut F Std.Usize W) (f : F) (num : W → Nat × Nat) (l : Windows) : Prop :=
  ∀ (i : Std.Usize) (h : i.val < l.length), ∃ w, call.call_mut f i = ok (w,f) ∧ num w = l[i.val]

/-- The windows come out in order, once each. -/
theorem listed {F W : Type} {call : core.ops.function.FnMut F Std.Usize W} {f : F} {num : W → Nat × Nat} {l : Windows} (gives : Gives call f num l)
    (n : Std.Usize) (all : n.val = l.length) :
    ∃ ws, (IteratorMap (IteratorRange core.iter.range.StepUsize) call).Yields ⟨⟨0#usize,n⟩,f⟩ ws ∧ ws.map num = l := by
  have lift {it : core.ops.range.Range Std.Usize} {xs : List Std.Usize} (h : (IteratorRange core.iter.range.StepUsize).Yields it xs)
      (small : ∀ x ∈ xs, x.val < l.length) :
      ∃ ws, (IteratorMap (IteratorRange core.iter.range.StepUsize) call).Yields ⟨it,f⟩ ws ∧ ws.map num = (xs.map UScalar.val).map fun i => l[i]! := by
    induction h with
    | @nil s t stop =>
      refine ⟨[],.nil (t := ⟨t,f⟩) ?_,rfl⟩
      change core.iter.adapters.map.Map.next _ _ _ = _
      unfold core.iter.adapters.map.Map.next
      exact (Straight.pass stop _).trans rfl
    | @cons s t x xs step _ ih =>
      obtain ⟨ws,run,is⟩ := ih fun y m => small y (List.mem_cons_of_mem _ m)
      have h := small x List.mem_cons_self
      obtain ⟨w,go,e⟩ := gives x h
      refine ⟨w :: ws,.cons (t := ⟨t,f⟩) ?_ run,?_⟩
      · change core.iter.adapters.map.Map.next _ _ _ = _
        unfold core.iter.adapters.map.Map.next
        refine (Straight.pass step _).trans ?_
        exact (Straight.pass go _).trans rfl
      · rw [List.map_cons,is,e]; simp [h]
  obtain ⟨xs,run,are⟩ := Iterator.Yields.range 0#usize n
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  rw [zero,Nat.sub_zero,← List.range_eq_range',all] at are
  obtain ⟨ws,go,is⟩ := lift run fun x m => by
    have := List.mem_map_of_mem (f := UScalar.val) m
    rw [are] at this; exact List.mem_range.mp this
  refine ⟨ws,go,?_⟩
  rw [is,are]
  apply List.ext_getElem (by simp)
  intro i a b
  simp only [List.getElem_map,List.getElem_range]
  exact getElem!_pos l i b

end WindowGaps
