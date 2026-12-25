import CommandRequests
import CommandIdentity

/-! The covered command lines, and what one word of them keeps alike in the two programs. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandTables CommandInputs CommandOptions CommandRead
namespace CommandLine
variable {σ : Type} [Foreign σ]

/-- The words that came before still count. -/
theorem stacked_more {j : Job} (h : j.stacked = true) (more : List String) : Job.stacked {j with given := j.given ++ more} = true := by
  unfold Job.stacked at h ⊢
  rw [List.any_append,h,Bool.true_or]

/-- A command with one of these words decides about the stack. -/
theorem stack_word {w : String} {on : Bool} (row : Keyword w (.switch .ExecutableStack on)) (j : Job) :
    Job.stacked {j with given := j.given ++ ["-z " ++ (cut w).1]} = true := by
  have rows : ∀ r ∈ keywords, (match r.2 with | .switch .ExecutableStack _ => true | _ => false) = true →
      ["-z execstack","-z noexecstack"].contains ("-z " ++ (cut r.1).1) = true := by decide +kernel
  cases row with
  | listed m =>
    unfold Job.stacked
    rw [List.any_append,List.any_cons,rows _ m rfl,Bool.true_or,Bool.or_true]

theorem given_carries {s : State} {b : Bald σ} (h : Carries s b) (more : List String) :
    Carries (s.link fun j => {j with given := j.given ++ more}) b := by
  have old := h.more
  refine carried% h h.switches ?_
  more old
  exact fun x => stacked_more (old.stacked x) more

theorem noted_carries {s : State} {b : Bald σ} (h : Carries s b) (n : String) : Carries (noted s n) b :=
  given_carries h _

def full (o : bald_args_tables.named.Named) (x : String) : Bool := !(o matches .SharedName) || x ≠ ""

theorem full_name {o x} (h : full o x = true) : o = .SharedName → x ≠ "" := by
  rintro rfl
  simpa [full] using h

/-- Lines of files, options from the tables, and the words that those take. -/
inductive Covered : List String → Prop
  | nil : Covered []
  | file {w ws} : isFile w = true → Covered ws → Covered (w::ws)
  | scope {w o ws} : scopes.lookup w = some o → Covered ws → Covered (w::ws)
  | kept {w o ws} : sections.lookup w = some o → Covered ws → Covered (w::ws)
  | removal {w o ws} : removals.lookup w = some o → Covered ws → Covered (w::ws)
  | kind {w m ws} : kinds.lookup w = some m → Covered ws → Covered (w::ws)
  | value {w o x ws} : operands.lookup w = some o → Covered ws → Covered (w::x::ws)
  | keyword {w k ws} : Keyword w k → Covered ws → Covered ("-z"::w::ws)
  | machine {w target ws} : targets.lookup w = some target → Covered ws → Covered ("-m"::w::ws)
  | setting {w o ws} : settings.lookup w = some o → Covered ws → Covered (w::ws)
  /-- An empty -soname takes the other handlers, which warn about it. -/
  | named {w o x ws} : names.lookup w = some o → full o x = true → Covered ws → Covered (w::x::ws)
  /-- `Spelled` also covers the value in a word of its own. -/
  | choice {w x c ws} : choice w x = some c → Covered ws → Covered ((w ++ "=" ++ x)::ws)
  /-- The address in a word of its own is in `Spelled` too. -/
  | base {w x n ws} : w ∈ bases → hexadecimal x = .ok n → Covered ws → Covered ((w ++ "=" ++ x)::ws)
  | request {w o ws} : requests.lookup w = some o → Covered ws → Covered (w::ws)
  /-- The other handlers split a list of archives. -/
  | asked {w x ws} : w ∈ askers → CommandRequests.fine w x → Covered ws → Covered (w::x::ws)
  | identity {x id ws} : LinkFinish.hexBytes x = .ok id → Covered ws → Covered (("--build-id" ++ "=" ++ ("0x" ++ x))::ws)
  | level {w ws} : w ∈ levels → Covered ws → Covered (w::ws)
  /-- GCC names its plugin in every link. -/
  | plugin {x ws} : Covered ws → Covered ("-plugin"::x::ws)
  /-- LLD reads `jobs=` as a number of threads. -/
  | hint {x ws} : ("jobs=".toList.isPrefixOf x.toList) = false → Covered ws → Covered (("-plugin-opt=" ++ x)::ws)

/-- `change` keeps all but the inputs. -/
theorem changed_rest {o} {s t : State} (e : changed o s = .ok t) :
    ∃ xs, t.job = {s.job with inputs := xs} ∧ t.dynamicLinker = s.dynamicLinker ∧ t.leading = s.leading ∧ t.shared = s.shared := by
  have add (s : State) (a) : (s.addInput a).job = {s.job with inputs := (added s.job.inputs s.groups a).1} ∧
      (s.addInput a).dynamicLinker = s.dynamicLinker ∧ (s.addInput a).leading = s.leading ∧ (s.addInput a).shared = s.shared := by
    rw [addInput_eq]; exact ⟨rfl,rfl,rfl,rfl⟩
  obtain _ | _ | b | b | _ | _ | _ | _ := o
  all_goals
    simp only [changed] at e
    repeat' split at e
    all_goals first
      | exact (invalid_not e).elim
      | (cases e; exact ⟨_,rfl,rfl,rfl,rfl⟩)
      | (cases e; exact ⟨_,add _ _⟩)

/-- An option that only changes the inputs keeps the rest alike. -/
theorem moved_carries {s t : State} {b : Bald σ} (h : Carries s b)
    (moved : ∃ xs, t.job = {s.job with inputs := xs} ∧ t.dynamicLinker = s.dynamicLinker ∧ t.leading = s.leading ∧ t.shared = s.shared) {i stack}
    (inputs : Inputs t i stack) (dirs : i.lib_dirs = b.input.lib_dirs) :
    Carries t {b with input := i, stack := stack} := by
  obtain ⟨xs,job,linker,first,came⟩ := moved
  have old := h.more
  refine ⟨inputs,h.elf,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [job]; exact h.kind
  · rw [job]; exact h.output
  · rw [job]; exact h.entry
  · rw [job]; simp only [dirs]; exact h.dirs
  · rw [job]; exact h.forced
  · rw [job]; exact h.gc
  · rw [job]; exact h.header
  · rw [job]; exact h.finish
  · rw [job]; exact h.switches
  · rw [job,linker]; exact h.loader
  · constructor <;> try rw [job]
    exacts [old.flavor,old.exports,old.tags,old.binds,old.unique,old.strict,old.undefined,old.multiple,old.commons,old.packs,old.marks,old.origin,old.relax,old.machine,old.root,old.paths,old.init,old.fini,old.audit,old.depaudit,old.filter,old.auxiliary,old.overlooked,old.required,
      old.hash,old.packed,old.orphans,old.soname,old.dependencies,old.standard,old.nearby,old.report,
      old.properties,old.retpoline,old.page,old.stack,old.base,old.quiet,old.fatal,old.shown,old.listed,old.lists,old.versions,old.definitions,old.assigned,old.data,old.leading.trans first.symm,came.trans old.left,old.weak,old.visible,old.stacked]

theorem section_only {w : String} {o} (h : (w,o) ∈ sections) :
    scopes.lookup w = none := by
  simp only [sections,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals exact rfl

theorem removal_only {w : String} {o} (h : (w,o) ∈ removals) :
    scopes.lookup w = none ∧ sections.lookup w = none := by
  simp only [removals,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals exact ⟨rfl,rfl⟩

theorem kind_only {w : String} {o} (h : (w,o) ∈ kinds) :
    scopes.lookup w = none ∧ sections.lookup w = none ∧ removals.lookup w = none
      ∧ operands.lookup w = none ∧ settings.lookup w = none ∧ names.lookup w = none ∧ modes.lookup w = some o ∧
      o ≠ .Shared true ∧ o ≠ .Relocatable true := by
  simp only [kinds,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,nofun,nofun⟩

theorem value_only {w : String} {o} (h : (w,o) ∈ operands) :
    scopes.lookup w = none ∧ sections.lookup w = none ∧ removals.lookup w = none ∧
      modes.lookup w = none ∧ settings.lookup w = none ∧ names.lookup w = none := by
  simp only [operands,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem setting_only {w : String} {o} (h : (w,o) ∈ settings) :
    scopes.lookup w = none ∧ sections.lookup w = none ∧ removals.lookup w = none ∧
      operands.lookup w = none := by
  simp only [settings,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

theorem named_only {w : String} {o} (h : (w,o) ∈ names) :
    scopes.lookup w = none ∧ sections.lookup w = none ∧ removals.lookup w = none ∧
      operands.lookup w = none ∧ settings.lookup w = none := by
  simp only [names,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Both programs leave out the same after one more option. -/
theorem removed_carries {s : State} {b : Bald σ} (h : Carries s b) (o : Removal) :
    Carries (gone s o) {b with common := removed b.common o, link := kept_names b.link o} := by
  have f := h.finish
  have old := h.more
  cases o <;>
    exact Carries.mk ⟨h.inputs.argv,h.inputs.settings,h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,
      h.inputs.matched,h.inputs.depth,h.inputs.items⟩ h.elf h.kind h.output h.entry h.dirs h.forced h.gc h.header
      (by simp only [gone,State.finishing,State.link,f]; rfl) h.switches h.loader (kept% old)

end CommandLine
