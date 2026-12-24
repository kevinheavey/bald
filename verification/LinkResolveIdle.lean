import LinkResolveReplay

/-! The replay in GNU ld's scan order needs no references to members that are already loaded.
Bald leaves them out of its queue, and drops the others to a member when it is loaded. -/
namespace LinkResolve
variable {t : Table}

theorem Due.lt_trans {a b c : Due} (h : a.Lt b) (k : b.Lt c) : a.Lt c := by unfold Due.Lt at *; omega
theorem Due.lt_irrefl (a : Due) : ¬a.Lt a := by unfold Due.Lt; omega
theorem Due.lt_total {a b : Due} : a.Lt b ∨ a = b ∨ b.Lt a := by
  obtain ⟨a1,a2,a3,a4⟩ := a
  obtain ⟨b1,b2,b3,b4⟩ := b
  unfold Due.Lt
  simp only [Due.mk.injEq]
  omega

/-- An item that has its turn first. -/
theorem first_item : ∀ (l : List Item), l ≠ [] → ∃ f rest, l.Perm (f :: rest) ∧ ∀ g ∈ f :: rest, ¬g.due.Lt f.due
  | [], h => (h rfl).elim
  | [e], _ => ⟨e,[],.refl _,by simp [Due.lt_irrefl]⟩
  | e :: d :: l, _ => by
    obtain ⟨f,rest,perm,least⟩ := first_item (d :: l) (by simp)
    by_cases lt : e.due.Lt f.due
    · refine ⟨e,f :: rest,List.Perm.cons _ perm,fun g mg => ?_⟩
      rcases List.mem_cons.mp mg with eq | mg
      · subst eq; exact Due.lt_irrefl _
      · exact fun h => least g mg (Due.lt_trans h lt)
    · refine ⟨f,e :: rest,(List.Perm.cons _ perm).trans (List.Perm.swap ..),fun g mg => ?_⟩
      rcases List.mem_cons.mp mg with eq | mg
      · subst eq; exact Due.lt_irrefl _
      · rcases List.mem_cons.mp mg with eq | mg
        · subst eq; exact lt
        · exact least g (List.mem_cons_of_mem _ mg)

/-- Idle references that have their turn before everything in `queue` can be dropped. -/
private theorem before {live : List Object} {queue : List Item} {own : Owners} {result : List Object} :
    ∀ (n : Nat) (idle : List Item), idle.length = n → (∀ e ∈ idle, e.wait.provider ∈ live) →
      (∀ rest : List Item, (∀ e ∈ rest, e.wait.provider ∈ live) → (∀ g ∈ rest, ∀ e ∈ queue, (∀ f ∈ queue, ¬f.due.Lt e.due) → ¬g.due.Lt e.due) →
        (queue = [] → rest = []) → Replay t live (rest ++ queue) own result) → Replay t live (idle ++ queue) own result := by
  intro n
  induction n with
  | zero =>
    intro idle size _ go
    cases List.eq_nil_of_length_eq_zero size
    exact go [] (by simp) (by simp) fun _ => rfl
  | succ n ih =>
    intro idle size in_ go
    by_cases early : (∀ g ∈ idle, ∀ e ∈ queue, (∀ f ∈ queue, ¬f.due.Lt e.due) → ¬g.due.Lt e.due) ∧ (queue = [] → idle = [])
    · exact go idle in_ early.1 early.2
    have ne : idle ≠ [] := by intro e; simp [e] at size
    obtain ⟨f,rest,perm,least⟩ := first_item idle ne
    have ahead : ∀ e ∈ queue, ¬e.due.Lt f.due := by
      intro e me lt
      apply early
      refine ⟨fun g mg h mh first gh => ?_,fun q => by simp [q] at me⟩
      have := least g (perm.subset mg)
      have h1 := first e me
      -- `e` is before the first idle one, and `h` is not after `e`.
      rcases Due.lt_total (a := h.due) (b := e.due) with x | x | x
      · exact this (Due.lt_trans (Due.lt_trans gh x) lt)
      · exact this (Due.lt_trans (x ▸ gh) lt)
      · exact h1 x
    refine .order (perm.append_right _) ?_
    refine .drop (fun g mg => ?_) (.inl (in_ f (perm.symm.subset List.mem_cons_self))) ?_
    · rcases List.mem_append.mp mg with m | m
      · exact least g (List.mem_cons_of_mem _ m)
      · exact ahead g m
    · exact ih rest (by have := perm.length_eq; simp at this; omega) (fun e m => in_ e (perm.symm.subset (List.mem_cons_of_mem _ m))) go

/-- References to loaded members change nothing in the replay. -/
theorem Replay.idle {live : List Object} {queue : List Item} {own : Owners} {result : List Object} (run : Replay t live queue own result) :
    ∀ idle : List Item, (∀ e ∈ idle, e.wait.provider ∈ live) → Replay t live (idle ++ queue) own result := by
  induction run with
  | done =>
    intro idle in_
    refine before _ idle rfl in_ fun rest _ _ e => ?_
    rw [e rfl]; exact .done
  | order perm _ ih =>
    intro idle in_
    exact .order (perm.append_left _) (ih idle in_)
  | @drop live e queue own result least why _ ih =>
    intro idle in_
    refine before _ idle rfl in_ fun rest here late _ => ?_
    have first : ∀ f ∈ e :: queue, ¬f.due.Lt e.due := fun f m => by
      rcases List.mem_cons.mp m with eq | m
      · subst eq; exact Due.lt_irrefl _
      · exact least f m
    refine .order List.perm_middle (.drop (fun f m => ?_) why (ih rest here))
    rcases List.mem_append.mp m with m | m
    · exact late f m e List.mem_cons_self first
    · exact least f m
  | @load live e queue own mid next more result least new open_ mine others claimed owned then_ _ ih =>
    intro idle in_
    refine before _ idle rfl in_ fun rest here late _ => ?_
    have first : ∀ f ∈ e :: queue, ¬f.due.Lt e.due := fun f m => by
      rcases List.mem_cons.mp m with eq | m
      · subst eq; exact Due.lt_irrefl _
      · exact least f m
    refine .order List.perm_middle (.load (fun f m => ?_) new open_ mine others claimed owned then_ ?_)
    · rcases List.mem_append.mp m with m | m
      · exact late f m e List.mem_cons_self first
      · exact least f m
    · have := ih rest fun f m => List.mem_append_left _ (here f m)
      rw [List.append_assoc]
      exact this

#print axioms Replay.idle
end LinkResolve
