import RelroPlace

/-! How far a layout can go, in the sizes and alignments of the sections: the total of `LoadBody.spent`. RELRO ends once
and one section is padded, so each costs its page or word once. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place
namespace LoadCosts
open LoadBody LoadStage

/-- The size and alignment of a section. A lazy GOT can also need a page for its header. -/
def needs (rules : plain.Rules) (T : Step.Section → plain.Traits) (s : Step.Section) : Nat :=
  (if LoadPlace.overlay s = true then 0 else s.size.val) + s.align.val + (if (T s).lazy = true then rules.pages.relro.val + s.align.val else 0)

/-- Only one section is the padded `.bss`. -/
theorem grows_once {rules : plain.Rules} {order : Slice Id} (once : (order.val.map number).Nodup) {i j : Nat}
    (a : grows rules order i) (b : grows rules order j) : i = j := by
  obtain ⟨x,f,h⟩ := a
  obtain ⟨y,g,k⟩ := b
  have e : number x = number y := Option.some.inj (h.symm.trans k)
  have lt : i < (order.val.map number).length := by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp f).1
  exact (List.Nodup.getElem?_inj lt once).mp (by rw [List.getElem?_map,List.getElem?_map,f,g,Option.map_some,Option.map_some,e])

/-- RELRO ends once. -/
theorem edge_once {rules : plain.Rules} {T : Step.Section → plain.Traits} {ss ss' : List Step.Section} (ahead : RelroPlace.Ahead rules T ss ss')
    (guarded : ∀ s ∈ ss, (rules.relro && (T s).relro) = true → loaded s ∧ s.flags.val.testBit 0)
    (last : ∀ (i j : Nat) s t, i < j → ss[i]? = some s → ss[j]? = some t → s.flags.val.testBit 0 → loaded t → t.flags.val.testBit 0)
    (front : ∀ (i j : Nat) s t, i < j → ss[i]? = some s → ss[j]? = some t → loaded t → loaded s) {i j : Nat} {s t : Step.Section}
    (f : ss[i]? = some s) (g : ss[j]? = some t) (a : exposed rules T s ∧ Edge rules T ss 0 i) (b : exposed rules T t ∧ Edge rules T ss 0 j) : i = j := by
  have less {i j : Nat} {s : Step.Section} (lt : i < j) (f : ss[i]? = some s) (a : exposed rules T s ∧ Edge rules T ss 0 i)
      (b : Edge rules T ss 0 j) : False := by
    obtain ⟨own,k,x,-,before,p,cx,-⟩ := a
    obtain ⟨m,y,-,before',q,cy,clear⟩ := b
    have after : i < m := by
      rcases Nat.lt_trichotomy i m with h|h|h
      · exact h
      · subst h
        obtain rfl := Option.some.inj (f.symm.trans q)
        have := own.2.symm.trans cy.2; cases this
      · exact absurd own (clear i s h lt f)
    have ly := (guarded y (List.mem_of_getElem? q) cy.2).1
    have ls := front i m s y after f q ly
    have ws := last k i x s before p f (guarded x (List.mem_of_getElem? p) cx.2).2 ls
    have := ahead.before i m s y after f q ls own.1 ws (.inl cy.2)
    rw [own.2] at this; cases this
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact (less h f a b.2).elim
  · exact h
  · exact (less h g b a.2).elim

open Classical in
/-- What happens at one position costs `c` there. -/
noncomputable def fee (P : Nat → Prop) (c n : Nat) : Nat := if P n then c else 0

open Classical in
/-- What happens before position `n` costs `c`, however often it happens. -/
noncomputable def paid (P : Nat → Prop) (c n : Nat) : Nat := if ∃ i < n, P i then c else 0

theorem paid_le (P : Nat → Prop) (c n : Nat) : paid P c n ≤ c := by unfold paid; split <;> omega

theorem paid_step {P : Nat → Prop} (c n : Nat) (one : ∀ i j, P i → P j → i = j) : paid P c n + fee P c n ≤ paid P c (n + 1) := by
  classical
  unfold paid fee
  by_cases h : P n
  · have no : ¬∃ i < n, P i := fun ⟨i,lt,p⟩ => by have := one i n p h; omega
    rw [ite_eq_right no,ite_eq_left h,ite_eq_left ⟨n,by omega,h⟩]; omega
  · rw [ite_eq_right h]
    by_cases k : ∃ i < n, P i
    · obtain ⟨i,lt,p⟩ := k
      rw [ite_eq_left ⟨i,lt,p⟩,ite_eq_left ⟨i,by omega,p⟩]; omega
    · rw [ite_eq_right k]; exact Nat.zero_le _

/-- RELRO ends before position `i`. -/
def Leaves (rules : plain.Rules) (T : Step.Section → plain.Traits) (ss : List Step.Section) (i : Nat) : Prop :=
  ∃ s, ss[i]? = some s ∧ exposed rules T s ∧ Edge rules T ss 0 i

theorem cost_needs {rules : plain.Rules} {T : Step.Section → plain.Traits} {order : Slice Id} {ss : List Step.Section} {n : Nat}
    {s : Step.Section} (at_ : ss[n]? = some s) :
    cost rules T order ss 0 n ≤ needs rules T s + fee (grows rules order) rules.word.val n + fee (Leaves rules T ss) rules.pages.relro.val n := by
  classical
  have word : (if grows rules order n then rules.word.val else 0) ≤ fee (grows rules order) rules.word.val n := by
    unfold fee; by_cases h : grows rules order n <;> simp [h]
  have page : (if exposed rules T s ∧ Edge rules T ss 0 n then rules.pages.relro.val else 0) ≤ fee (Leaves rules T ss) rules.pages.relro.val n := by
    unfold fee
    by_cases h : exposed rules T s ∧ Edge rules T ss 0 n
    · rw [ite_eq_left h,ite_eq_left ⟨s,at_,h⟩]
    · rw [ite_eq_right h]; exact Nat.zero_le _
  unfold cost needs
  rw [at_]
  simp only
  by_cases o : LoadPlace.overlay s = true
  · rw [ite_eq_left o,ite_eq_left o]; omega
  rw [ite_eq_right o,ite_eq_right o]
  by_cases l : (T s).lazy = true
  · rw [ite_eq_left l,ite_eq_left l]; exact le_trans (Nat.le_of_eq (by omega)) (Nat.le_trans (Nat.add_le_add_left word (s.size.val + s.align.val + (rules.pages.relro.val + s.align.val))) (Nat.le_add_right ..))
  · rw [ite_eq_right l,ite_eq_right l]; exact le_trans (Nat.add_le_add (Nat.add_le_add_left word _) page) (by omega)

/-- All sections together cost their sizes and alignments, one word and one page. -/
theorem total {rules : plain.Rules} {T : Step.Section → plain.Traits} {order : Slice Id} {ss : List Step.Section}
    (once : (order.val.map number).Nodup) (edge : ∀ i j, Leaves rules T ss i → Leaves rules T ss j → i = j) :
    spent rules T order ss 0 ss.length ≤ (ss.map (needs rules T)).sum + rules.word.val + rules.pages.relro.val := by
  have all_ (n : Nat) (le : n ≤ ss.length) : spent rules T order ss 0 n ≤ ((ss.take n).map (needs rules T)).sum +
      paid (grows rules order) rules.word.val n + paid (Leaves rules T ss) rules.pages.relro.val n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have ih := ih (by omega)
      have at_ : ss[n]? = some (ss[n]'(by omega)) := List.getElem?_eq_getElem _
      generalize ss[n]'(by omega) = s at at_
      have sum : ((ss.take (n + 1)).map (needs rules T)).sum = ((ss.take n).map (needs rules T)).sum + needs rules T s := by
        rw [List.take_add_one,at_]; simp
      have words := paid_step (P := grows rules order) rules.word.val n fun _ _ => grows_once once
      have pages := paid_step (P := Leaves rules T ss) rules.pages.relro.val n edge
      have here := cost_needs (rules := rules) (T := T) (order := order) at_
      rw [sum]
      show spent rules T order ss 0 n + cost rules T order ss 0 n ≤ _
      omega
  have := all_ ss.length le_rfl
  rw [List.take_length] at this
  exact le_trans this (Nat.add_le_add (Nat.add_le_add_left (paid_le ..) _) (paid_le ..))

/-- What a `.tbss` section adds to the thread-local block. -/
def hang (s : Step.Section) : Nat := if LoadPlace.overlay s = true then s.size.val + s.align.val else 0

/-- All `.tbss` sections together pass the end of memory by their sizes and alignments and one word. -/
theorem hung {rules : plain.Rules} {order : Slice Id} {ss : List Step.Section} (once : (order.val.map number).Nodup) :
    ∃ h, Hung rules order ss (fun _ => True) h ∧ upTo h ss.length ≤ (ss.map hang).sum + rules.word.val := by
  classical
  refine ⟨fun i => (ss[i]?.map hang).getD 0 + fee (grows rules order) rules.word.val i,fun i s _ f own => ?_,?_⟩
  · simp only [f,Option.map_some,Option.getD_some,hang,own,ite_true]
    exact ⟨Nat.le_add_right ..,fun g => by unfold fee; rw [ite_eq_left g]⟩
  have all_ (n : Nat) (le : n ≤ ss.length) : upTo (fun i => (ss[i]?.map hang).getD 0 + fee (grows rules order) rules.word.val i) n ≤
      ((ss.take n).map hang).sum + paid (grows rules order) rules.word.val n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have ih := ih (by omega)
      have at_ : ss[n]? = some (ss[n]'(by omega)) := List.getElem?_eq_getElem _
      generalize ss[n]'(by omega) = s at at_
      have sum : ((ss.take (n + 1)).map hang).sum = ((ss.take n).map hang).sum + hang s := by
        rw [List.take_add_one,at_]; simp
      have words := paid_step (P := grows rules order) rules.word.val n fun _ _ => grows_once once
      rw [sum]
      show upTo _ n + ((ss[n]?.map hang).getD 0 + fee (grows rules order) rules.word.val n) ≤ _
      rw [at_]
      simp only [Option.map_some,Option.getD_some]
      omega
  have := all_ ss.length le_rfl
  rw [List.take_length] at this
  exact le_trans this (Nat.add_le_add_left (paid_le ..) _)

#print axioms hung
#print axioms total
end LoadCosts
