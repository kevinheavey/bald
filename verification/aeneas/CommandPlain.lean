import CommandLine

/-! What covered lines leave alone in the reference's job. -/
open LinkReference.Command CommandWords CommandInputs CommandOptions CommandLine CommandRead
namespace CommandPlain

/-- The job is the first one, up to what covered lines set. -/
def Plain (s : State) : Prop :=
  s.dynamicLinker = true ∧
  (∃ now copies relro hashStyle interpreter executableStack, s.job.loading = {defaults.job.loading with
    now, copies, interpreter, executableStack, output := {defaults.job.loading.output with relro, hashStyle}}) ∧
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
    obtain ⟨a,⟨now,copies,relro,hash,path,stack,loading⟩,⟨strip,discard,id,finish⟩,c⟩ := h
    rcases o with on | on | on | (_ | _ | _)
    · exact ⟨a,⟨_,_,_,_,_,_,loading⟩,⟨_,_,_,finish⟩,c⟩
    · exact ⟨a,⟨_,_,_,_,_,_,loading⟩,⟨_,_,_,finish⟩,c⟩
    · exact ⟨a,⟨_,_,_,_,_,_,loading⟩,⟨_,_,_,by simp only [kept,State.finishing,State.link,noted,finish]; rfl⟩,c⟩
    all_goals exact ⟨a,⟨_,_,_,_,_,_,by simp only [kept,State.output',State.loading,State.link,noted,loading]; rfl⟩,⟨_,_,_,finish⟩,c⟩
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
    · cases c
      obtain ⟨_,⟨now,copies,relro,hash,path,stack,loading⟩,b⟩ := h
      exact ⟨rfl,⟨_,_,_,_,_,_,by simp only [State.loading,State.link,noted,loading]; rfl⟩,b⟩
  | keyword known _ ih =>
    intro s t e h
    rw [read_keyword known] at e
    refine ih e ?_
    obtain ⟨a,⟨now,copies,relro,hash,path,stack,loading⟩,b⟩ := h
    refine ⟨a,?_,b⟩
    simp only [keyed,State.loading,State.link,noted,loading]
    simp only [keywords,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at known
    obtain ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ := known <;> exact ⟨_,_,_,_,_,_,rfl⟩
  | machine _ ih =>
    intro s t e h
    rw [read_machine] at e
    exact ih e ⟨h.1,h.2.1,h.2.2.1,.inr rfl,h.2.2.2.2⟩
  | level l _ ih => intro s t e h; rw [read_level l] at e; exact ih e h
  | plugin _ ih => intro s t e h; rw [read_plugin] at e; exact ih e (note h _)
  | hint _ ih => intro s t e h; rw [read_hint] at e; exact ih e (note h _)

theorem start_plain : Plain defaults := ⟨rfl,⟨_,_,_,_,_,_,rfl⟩,⟨_,_,_,rfl⟩,.inl rfl,rfl,rfl,rfl,fun _ => rfl⟩

/-- Then the last step of the reference only settles the kind: an executable for which the command names a
dynamic linker uses it. A PIE has to name one, or refuse one. -/
theorem finish_plain {s t : State} (h : Plain s) (e : s.finish = .ok t) : ∃ kind, t.job = {s.job with kind} ∧
    (s.job.kind = .pie → s.job.loading.interpreter.isSome = true) ∧
    (kind = s.job.kind ∨ s.job.kind = .executable ∧ s.job.loading.interpreter.isSome = true ∧ kind = .dynamic) := by
  obtain ⟨link,⟨now,copies,relro,hash,path,stack,loading⟩,⟨strip,discard,id,finish⟩,_⟩ := h
  have settled : s.job.finish.settle = .ok s.job.finish := by rw [finish]; rfl
  have quiet : s.job.loading.missing.fatal = false := by rw [loading]; rfl
  have whole : s.job.finish.relocatable = false := by rw [finish]
  unfold State.finish at e
  rw [settled] at e
  simp only [Bind.bind,Except.bind,State.link] at e
  simp [quiet,whole,link] at e
  split at e
  · rename_i dynamic
    split at e <;> cases e
    all_goals
      refine ⟨_,rfl,by simp [dynamic.1],?_⟩
      first
        | exact .inl rfl
        | exact .inr ⟨dynamic.1,by simpa using dynamic.2,rfl⟩
  · split at e
    · exact (invalid_not e).elim
    · rename_i no
      cases e
      exact ⟨_,rfl,fun pie => by simpa [pie,Option.isSome_iff_ne_none] using no,.inl rfl⟩

#print axioms plain
#print axioms finish_plain
end CommandPlain
