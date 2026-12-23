import CommandRead

/-! The covered command lines, and what one word of them keeps alike in the two programs. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandInputs CommandOptions CommandRead
namespace CommandLine
variable {σ : Type} [Foreign σ]

theorem noted_carries {s : State} {b : Bald σ} (h : Carries s b) (n : String) : Carries (noted s n) b :=
  ⟨⟨h.inputs.argv,h.inputs.settings,h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,h.inputs.matched,
    h.inputs.depth,h.inputs.items⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,h.header,h.finish,h.switches,h.loader⟩

/-- Lines of files, options from the tables, and the words that those take. -/
inductive Covered : List String → Prop
  | nil : Covered []
  | file {w ws} : isFile w = true → Covered ws → Covered (w::ws)
  | scope {w o ws} : scopes.lookup w = some o → Covered ws → Covered (w::ws)
  | kept {w o ws} : sections.lookup w = some o → Covered ws → Covered (w::ws)
  | removal {w o ws} : removals.lookup w = some o → Covered ws → Covered (w::ws)
  | kind {w m ws} : kinds.lookup w = some m → Covered ws → Covered (w::ws)
  | value {w o x ws} : operands.lookup w = some o → Covered ws → Covered (w::x::ws)
  | keyword {w k ws} : (w,k) ∈ keywords → Covered ws → Covered ("-z"::w::ws)
  /-- The default for x86-64 on Linux, which a compiler still names. -/
  | machine {ws} : Covered ws → Covered ("-m"::"elf_x86_64"::ws)
  | level {w ws} : w ∈ levels → Covered ws → Covered (w::ws)
  /-- GCC names its plugin in every link. -/
  | plugin {x ws} : Covered ws → Covered ("-plugin"::x::ws)
  | hint {x ws} : Covered ws → Covered (("-plugin-opt=" ++ x)::ws)

theorem _root_.CommandOptions.Spare.less {b : Bald σ} {k n : Nat} (h : Spare b k) (le : n ≤ k) : Spare b n := by
  refine ⟨⟨?_,?_,?_,fun d gnu => ?_⟩,?_,?_,?_⟩
  · have := h.inputs.inputs; omega
  · have := h.inputs.stack; omega
  · have := h.inputs.ordinal; omega
  · have := h.inputs.depth d gnu; omega
  · have := h.dirs; omega
  · have := h.forced; omega
  · have := h.plugins; omega

/-- `change` keeps all but the inputs. -/
theorem changed_rest {o} {s t : State} (e : changed o s = .ok t) :
    t.job.kind = s.job.kind ∧ t.job.output = s.job.output ∧ t.job.options = s.job.options ∧
    t.job.explicitEntry = s.job.explicitEntry ∧ t.job.dirs = s.job.dirs ∧ t.job.gc = s.job.gc ∧
    t.job.frameHeader = s.job.frameHeader ∧ t.job.finish = s.job.finish ∧ t.job.loading = s.job.loading := by
  have add (s : State) (a) : (s.addInput a).job = {s.job with inputs := (added s.job.inputs s.groups a).1} := by
    rw [addInput_eq]
  obtain _ | _ | b | b | _ | _ | _ | _ := o
  all_goals
    simp only [changed] at e
    repeat' split at e
    all_goals first | exact (invalid_not e).elim | (cases e; simp [add])

theorem changed_carries {s t : State} {b : Bald σ} (h : Carries s b) {o} (e : changed o s = .ok t) {i stack}
    (inputs : Inputs t i stack) (dirs : i.lib_dirs = b.input.lib_dirs) :
    Carries t {b with input := i, stack := stack} := by
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := changed_rest e
  refine ⟨inputs,h.elf,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [e1]; exact h.kind
  · rw [e2]; exact h.output
  · have := h.entry
    unfold Start at this ⊢
    rw [e4,e3]; exact this
  · rw [e5]; simp only [dirs]; exact h.dirs
  · rw [e3]; exact h.forced
  · rw [e6]; exact h.gc
  · rw [e7]; exact h.header
  · rw [e8]; exact h.finish
  · rw [e9]; exact h.switches
  · rw [e9]; exact h.loader

theorem kind_only {w : String} {m} (h : (w,m) ∈ kinds) : scopes.lookup w = none ∧ sections.lookup w = none ∧
    operands.lookup w = none ∧ removals.lookup w = none ∧ modes.lookup w = some m ∧ m ≠ .Shared true ∧ ∀ c, m ≠ .Relocatable c := by
  simp only [kinds,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,nofun,nofun⟩

theorem value_only {w : String} {o} (h : (w,o) ∈ operands) : scopes.lookup w = none ∧ sections.lookup w = none ∧
    modes.lookup w = none ∧ removals.lookup w = none := by
  simp only [operands,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

theorem section_only {w : String} {o} (h : (w,o) ∈ sections) : scopes.lookup w = none := by
  simp only [sections,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals rfl

theorem removal_only {w : String} {o} (h : (w,o) ∈ removals) :
    scopes.lookup w = none ∧ sections.lookup w = none := by
  simp only [removals,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals exact ⟨rfl,rfl⟩

/-- Both programs leave out the same after one more option. -/
theorem removed_carries {s : State} {b : Bald σ} (h : Carries s b) (o : Removal) :
    Carries (gone s o) {b with common := removed b.common o, link := kept_names b.link o} := by
  have f := h.finish
  cases o <;>
    exact ⟨⟨h.inputs.argv,h.inputs.settings,h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,
      h.inputs.matched,h.inputs.depth,h.inputs.items⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,h.header,
      by simp only [gone,State.finishing,State.link,f]; rfl,h.switches,h.loader⟩

theorem then_ok {α β : Type} {x : LinkObjects.ResultOf α} {f : α → LinkObjects.ResultOf β} {t : β}
    (h : x >>= f = .ok t) : ∃ y, x = .ok y ∧ f y = .ok t := by
  cases x with
  | error m => cases h
  | ok y => exact ⟨y,rfl,h⟩

end CommandLine
