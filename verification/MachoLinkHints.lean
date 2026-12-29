import MachoLinkMeaning

/-! Carrying out optimization hints one after another, as linkers do: first the groups that make one address, then the
repeated `adrp`. If each step keeps its group's effect on the words that it finds, the result is what the claim about
whole links asks for (`Loosened`). -/
namespace MachoLink.Meaning

/-- `nop` -/
def nothing : Nat := 0xd503201f

/-- What one hint may do to the words of a piece at `a`. A linker can always leave them as they are. -/
inductive Step (cell : Nat → Option Int) (a : Nat) (h : Nat × List Nat) (now : Nat → Nat) : (Nat → Nat) → Prop
  | keep : Step cell a h now now
  | group {new : Nat → Nat} : isPages h = false → (∀ o, o ∉ h.2 → new o = now o) →
      (run cell (h.2.map fun o => (a+o,new o))).isSome = true →
      run cell (h.2.map fun o => (a+o,new o)) = run cell (h.2.map fun o => (a+o,now o)) → Step cell a h now new
  | page {new : Nat → Nat} {first o : Nat} : isPages h = true → h.2 = [first,o] → Repeats a now o first → new o = nothing →
      (∀ k, k ≠ o → new k = now k) → Step cell a h now new

/-- The steps for some hints, in order. -/
inductive Steps (cell : Nat → Option Int) (a : Nat) : List (Nat × List Nat) → (Nat → Nat) → (Nat → Nat) → Prop
  | none {now : Nat → Nat} : Steps cell a [] now now
  | more {h : Nat × List Nat} {hs : List (Nat × List Nat)} {now mid new : Nat → Nat} : Step cell a h now mid → Steps cell a hs mid new →
      Steps cell a (h :: hs) now new

/-- No instruction belongs to two groups. The compiler only gives a hint if nothing else uses the registers in between. -/
def Separate (hints : List (Nat × List Nat)) : Prop := hints.Pairwise fun g h => ∀ o ∈ g.2, o ∉ h.2

theorem groups_alike {cell a} : ∀ {hs : List (Nat × List Nat)} {want new : Nat → Nat}, Steps cell a hs want new → Separate hs →
    (∀ h ∈ hs, isPages h = false) →
    (∀ h ∈ hs, Alike cell a want new h.2) ∧ ∀ o, (∀ h ∈ hs, o ∉ h.2) → new o = want o
  | [], _, _, .none, _, _ => ⟨by simp,fun _ _ => rfl⟩
  | h :: hs, want, new, .more (mid := mid) step rest, apart, kinds => by
    obtain ⟨here,later⟩ := List.pairwise_cons.mp apart
    obtain ⟨all,others⟩ := groups_alike rest later fun g hg => kinds g (List.mem_cons_of_mem _ hg)
    have outside : ∀ o, o ∉ h.2 → mid o = want o := by
      cases step with
      | keep => exact fun _ _ => rfl
      | group _ same => exact same
      | page page => rw [kinds h List.mem_cons_self] at page; cases page
    have kept : ∀ o ∈ h.2, new o = mid o := fun o ho => others o fun g hg => here g hg o ho
    refine ⟨fun g hg => ?_,fun o ho => ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · have eq : (g.2.map fun o => (a+o,new o)) = g.2.map fun o => (a+o,mid o) :=
          List.map_congr_left fun o ho => by rw [kept o ho]
        cases step with
        | keep => exact .inl kept
        | group _ _ some same => exact .inr (by rw [eq]; exact ⟨some,same⟩)
        | page page => rw [kinds g List.mem_cons_self] at page; cases page
      · have eq : ∀ o ∈ g.2, mid o = want o := fun o ho => outside o fun no => here g hg o no ho
        have same : (g.2.map fun o => (a+o,mid o)) = g.2.map fun o => (a+o,want o) := List.map_congr_left fun o ho => by rw [eq o ho]
        rcases all g hg with id | ⟨some,run⟩
        · exact .inl fun o ho => (id o ho).trans (eq o ho)
        · exact .inr ⟨some,by rw [run,same]⟩
    · rw [others o fun g hg => ho g (List.mem_cons_of_mem _ hg),outside o (ho h List.mem_cons_self)]

/-- What was there before the words that are left out now. -/
structure Left (hints : List (Nat × List Nat)) (a : Nat) (mid now : Nat → Nat) (skipped : List (Nat × Nat)) : Prop where
  before : ∀ o, before skipped now o = mid o
  skips : ∀ s ∈ skipped, now s.1 = nothing ∧ ∃ h ∈ hints, isPages h = true ∧ h.2.getLast? = some s.1 ∧ ∃ first ∈ h.2, Repeats a mid s.1 first
  gone : ∀ o, now o ≠ mid o → ∃ s ∈ skipped, s.1 = o

theorem Left.unless {hints a mid now skipped} (h : Left hints a mid now skipped) {o : Nat} (not : now o ≠ nothing) : now o = mid o := by
  by_cases e : now o = mid o
  · exact e
  · obtain ⟨s,hs,rfl⟩ := h.gone o e
    exact absurd (h.skips s hs).1 not

theorem pages_left {cell a} {hints : List (Nat × List Nat)} {mid : Nat → Nat} : ∀ {hs : List (Nat × List Nat)} {now new : Nat → Nat} {skipped},
    Steps cell a hs now new → (∀ h ∈ hs, h ∈ hints ∧ isPages h = true) → Left hints a mid now skipped →
    ∃ all, Left hints a mid new all
  | [], _, _, _, .none, _, left => ⟨_,left⟩
  | h :: hs, now, new, skipped, .more (mid := next) step rest, known, left => by
    have more := fun g hg => known g (List.mem_cons_of_mem _ hg)
    obtain ⟨mem,page⟩ := known h List.mem_cons_self
    cases step with
    | keep => exact pages_left rest more left
    | group no => rw [page] at no; cases no
    | @page _ first o _ is repeats gone same =>
      have adrp : ∀ k, now k &&& 0x9f000000 = 0x90000000 → now k = mid k := fun k is => left.unless fun no => by
        rw [no] at is; exact absurd is (by decide)
      have ho := adrp o repeats.2.2.1
      have hf := adrp first repeats.2.1
      refine pages_left (skipped := (o,mid o) :: skipped) rest more ⟨fun k => ?_,fun s hs => ?_,fun k ne => ?_⟩
      · by_cases e : k = o
        · subst e; simp [Meaning.before]
        · have := left.before k
          have ne : (k == o) = false := beq_false_of_ne e
          simp only [Meaning.before,List.lookup_cons,ne,same k e] at this ⊢
          exact this
      · rcases List.mem_cons.mp hs with rfl | hs
        · refine ⟨gone,h,mem,page,by simp [is],first,by simp [is],?_⟩
          simpa only [Repeats,ho,hf] using repeats
        · obtain ⟨none_,more⟩ := left.skips s hs
          refine ⟨?_,more⟩
          by_cases e : s.1 = o
          · rw [e]; exact gone
          · rw [same _ e]; exact none_
      · by_cases e : k = o
        · exact ⟨_,List.mem_cons_self,e.symm⟩
        · rw [same k e] at ne
          obtain ⟨s,hs,h⟩ := left.gone k ne
          exact ⟨s,List.mem_cons_of_mem _ hs,h⟩

/-- **Carrying out all hints gives what the claim asks for**: the groups first, then the repeated pages. A linker may leave
out hints, in particular groups that share no instruction with those that it uses. -/
theorem steps_loosened {cell a} {hints groups pages : List (Nat × List Nat)} {want mid new : Nat → Nat}
    (first : Steps cell a groups want mid) (second : Steps cell a pages mid new) (apart : Separate groups)
    (areGroups : ∀ h ∈ groups, h ∈ hints ∧ isPages h = false) (arePages : ∀ h ∈ pages, h ∈ hints ∧ isPages h = true)
    (all : ∀ h ∈ hints, isPages h = false → h ∈ groups ∨ ∀ g ∈ groups, ∀ o ∈ h.2, o ∉ g.2) :
    ∃ skipped, Loosened cell hints a want new skipped := by
  obtain ⟨alike,others⟩ := groups_alike first apart fun h hh => (areGroups h hh).2
  obtain ⟨skipped,left⟩ := pages_left (hints := hints) (mid := mid) (skipped := []) second arePages
    ⟨fun o => by simp [Meaning.before],by simp,fun o no => absurd rfl no⟩
  have same : before skipped new = mid := funext left.before
  refine ⟨skipped,⟨fun h hh no => ?_,fun h _ o _ alone => ?_,fun s hs => ?_⟩⟩
  · rw [same]
    rcases all h hh no with used | free
    · exact alike h used
    · exact .inl fun o ho => others o fun g hg => free g hg o ho
  · rw [same]
    refine others o fun g hg mem => ?_
    have := List.any_eq_false.mp alone g (areGroups g hg).1
    simp [(areGroups g hg).2,mem] at this
  · rw [same]; exact left.skips s hs

end MachoLink.Meaning
