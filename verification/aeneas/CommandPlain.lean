import CommandLine

/-! What covered lines leave alone in the reference's job. -/
open LinkReference.Command CommandWords CommandInputs CommandOptions CommandLine CommandRead
namespace CommandPlain

/-- The job is the first one, up to what covered lines set. -/
def Plain (s : State) : Prop :=
  s.dynamicLinker = true ∧
  (∃ now copies relro hashStyle, s.job.loading =
    {defaults.job.loading with now, copies, output := {defaults.job.loading.output with relro, hashStyle}}) ∧
  (∃ strip discard buildId, s.job.finish = {strip,discard,buildId}) ∧
  (s.job.machine = none ∨ s.job.machine = some 62) ∧ s.job.sysroot = defaults.job.sysroot ∧ s.job.systemDirs = defaults.job.systemDirs ∧
  s.job.options.definitions = [] ∧ (s.job.explicitEntry = false → s.job.options.start = defaults.job.options.start)

theorem plain_changed {o} {s t : State} (h : Plain s) (e : changed o s = .ok t) : Plain t := by
  cases o with
  | Push => cases e; exact h
  | AsNeeded | WholeArchive => cases e; exact h
  | Pop =>
    simp only [changed] at e
    split at e
    · cases e; exact h
    · exact (invalid_not e).elim
  | Bracket b =>
    have add {s : State} (h : Plain s) (a) : Plain (s.addInput a) := by
      unfold State.addInput
      split <;> exact h
    cases b <;> simp only [changed] at e
    all_goals
      repeat' split at e
      all_goals first
        | exact (invalid_not e).elim
        | (cases e; exact h)
        | (cases e; exact add (by exact h) _)

theorem plain {ws : List String} (covered : Covered ws) : ∀ {s t : State}, parse s ws = .ok t → Plain s → Plain t := by
  have note {s : State} (h : Plain s) (n) : Plain (noted s n) := h
  induction covered with
  | nil =>
    intro s t e h
    simp only [parse] at e
    split at e
    · exact (invalid_not e).elim
    · cases e; exact h
  | file f _ ih =>
    intro s t e h
    rw [read_file _ f] at e
    refine ih e ?_
    unfold State.add State.addInput
    split <;> exact h
  | scope look _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := read_scope (lookup_mem look)
    rw [read] at e
    obtain ⟨u,c,e⟩ := then_ok e
    exact ih e (plain_changed (note h n) c)
  | @kept w o _ look _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := read_section (lookup_mem look)
    rw [read] at e
    refine ih e ?_
    obtain ⟨a,⟨now,copies,relro,hash,loading⟩,⟨strip,discard,id,finish⟩,c⟩ := h
    rcases o with on | on | on | (_ | _ | _)
    · exact ⟨a,⟨_,_,_,_,loading⟩,⟨_,_,_,finish⟩,c⟩
    · exact ⟨a,⟨_,_,_,_,loading⟩,⟨_,_,_,finish⟩,c⟩
    · exact ⟨a,⟨_,_,_,_,loading⟩,⟨_,_,_,by simp only [kept,State.finishing,State.link,noted,finish]; rfl⟩,c⟩
    all_goals exact ⟨a,⟨_,_,_,_,by simp only [kept,State.output',State.loading,State.link,noted,loading]; rfl⟩,⟨_,_,_,finish⟩,c⟩
  | @removal w o _ look _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := read_removal (lookup_mem look)
    rw [read] at e
    refine ih e ?_
    obtain ⟨a,b,⟨strip,discard,id,finish⟩,c⟩ := h
    cases o <;> exact ⟨a,b,⟨_,_,_,by simp only [gone,State.finishing,State.link,noted,finish]; rfl⟩,c⟩
  | @kind w m _ look _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := read_kind (lookup_mem look)
    rw [read] at e
    refine ih e ?_
    cases m <;> exact h
  | @value w o x _ look _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := read_value (lookup_mem look)
    rw [read] at e
    obtain ⟨u,c,e⟩ := then_ok e
    refine ih e ?_
    cases o
    · cases c; exact h
    · obtain ⟨y,_,c⟩ := then_ok c
      cases c
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,nofun⟩
    · cases c; exact h
    · cases c
      unfold State.add State.addInput
      split <;> exact h
    · obtain ⟨y,_,c⟩ := then_ok c
      cases c
      exact h
  | keyword known _ ih =>
    intro s t e h
    rw [read_keyword known] at e
    refine ih e ?_
    obtain ⟨a,⟨now,copies,relro,hash,loading⟩,b⟩ := h
    refine ⟨a,?_,b⟩
    simp only [keyed,State.loading,State.link,noted,loading]
    simp only [keywords,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at known
    obtain ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ := known <;> exact ⟨_,_,_,_,rfl⟩
  | machine _ ih =>
    intro s t e h
    rw [read_machine] at e
    exact ih e ⟨h.1,h.2.1,h.2.2.1,.inr rfl,h.2.2.2.2⟩

theorem start_plain : Plain defaults := ⟨rfl,⟨_,_,_,_,rfl⟩,⟨_,_,_,rfl⟩,.inl rfl,rfl,rfl,rfl,fun _ => rfl⟩

/-- Then the last step of the reference changes nothing. It refuses a PIE, for which a command has to
name a dynamic linker or refuse one. -/
theorem finish_plain {s t : State} (h : Plain s) (e : s.finish = .ok t) : t.job = s.job ∧ s.job.kind ≠ .pie := by
  obtain ⟨link,⟨now,copies,relro,hash,loading⟩,⟨strip,discard,id,finish⟩,_⟩ := h
  have settled : s.job.finish.settle = .ok s.job.finish := by rw [finish]; rfl
  have quiet : s.job.loading.missing.fatal = false ∧ s.job.loading.interpreter = none := by rw [loading]; exact ⟨rfl,rfl⟩
  have whole : s.job.finish.relocatable = false := by rw [finish]
  unfold State.finish at e
  rw [settled] at e
  simp only [Bind.bind,Except.bind,State.link] at e
  simp [quiet,whole,link] at e
  split at e
  · exact (invalid_not e).elim
  · rename_i no
    cases e
    exact ⟨rfl,no⟩

#print axioms plain
#print axioms finish_plain
end CommandPlain
