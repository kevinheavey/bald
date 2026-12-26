import CommandLine

/-! What covered lines leave alone in the reference's job, and what its last step does. -/
open LinkReference.Command CommandWords CommandTables CommandInputs CommandOptions CommandLine CommandRead CommandSettings
namespace CommandPlain

/-- The tags that name something: DT_AUDIT, DT_DEPAUDIT, DT_FILTER and DT_AUXILIARY. -/
def tagKinds : List Nat := [0x6ffffefc,0x6ffffefb,0x7fffffff,0x7ffffffd]

/-- Only an entry option changes the start, and only `-z max-page-size` the page. No covered option
is `--noinhibit-exec` or `--chroot`. -/
def Plain (s : State) : Prop :=
  (s.job.explicitEntry = false → s.job.options.start = defaults.job.options.start) ∧
  (s.job.given.contains "-z max-page-size" = false → s.job.loading.pageSize = 4096) ∧
  (∀ t ∈ s.job.loading.tags, t.1 ∈ tagKinds) ∧
  s.job.loading.globs = [] ∧
  s.job.loading.missing.force = false ∧ s.job.chroot = ""

/-- More words change nothing here. -/
theorem plain_given {s : State} (h : Plain s) (more : List String) : Plain (s.link fun j => {j with given := j.given ++ more}) := by
  refine ⟨h.1,fun none_ => h.2.1 ?_,h.2.2⟩
  have none_ : (s.job.given ++ more).contains "-z max-page-size" = false := none_
  rw [List.contains_append,Bool.or_eq_false_iff] at none_
  exact none_.1

theorem plain_changed {o} {s t : State} (h : Plain s) (e : changed o s = .ok t) : Plain t := by
  obtain ⟨xs,job,_⟩ := changed_rest e
  unfold Plain
  rw [job]
  exact h

theorem plain_setting {o} {s : State} (h : Plain s) : Plain (CommandSettings.applied o s) := by
  unfold Plain at h ⊢
  rcases o with _ | _ | (_ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [CommandSettings.applied,State.loading,State.link,State.undefined,State.missing,State.mark,State.output',State.options,
      State.relaxation,State.finishing] <;> exact h

theorem plain_choice {c} {s t : State} (h : Plain s) (e : chose c s = .ok t) : Plain t := by
  unfold Plain at h
  rcases c with _ | _ | _ | (_ | _ | _ | _ | _) | _ | (_ | _ | _) | _ | _ | _ | _ | _ | (_ | _ | _) | (_ | _ | _ | _ | _ | _) | _ <;> cases e <;>
    simp only [Plain,State.loading,State.link,State.undefined,State.missing,State.output',State.options,State.finishing] <;>
    exact h

theorem plain_based {w x : String} {s t : State} (h : Plain s) (e : based w s x = .ok t) : Plain t := by
  unfold based at e
  dsimp only at e
  split at e
  all_goals
    obtain ⟨_,_,e⟩ := then_ok e
    cases e
    unfold Plain
    simp only [State.loading,State.link]
    repeat' split
    all_goals exact h

theorem plain_asked {w x : String} {s t : State} (h : Plain s) (e : CommandRequests.asked w s x = .ok t) : Plain t := by
  unfold CommandRequests.asked at e
  by_cases c : w = "--version-script"
  · rw [ite_eq_left c] at e
    split at e
    · exact (invalid_not e).elim
    · cases e; exact h
  rw [ite_eq_right c] at e
  by_cases c : w = "--dynamic-list"
  · rw [ite_eq_left c] at e
    cases e; exact h
  rw [ite_eq_right c] at e
  by_cases c : w = "--export-dynamic-symbol-list"
  · rw [ite_eq_left c] at e
    cases e; exact h
  rw [ite_eq_right c] at e
  by_cases c : w = "--exclude-libs"
  · rw [ite_eq_left c] at e
    cases e; exact h
  rw [ite_eq_right c] at e
  by_cases c : w = "--format"
  · rw [ite_eq_left c] at e
    split at e
    all_goals
      dsimp only at e
      split at e
      · cases e; exact h
      · obtain ⟨_,no,_⟩ := then_ok e
        exact (invalid_not no).elim
  rw [ite_eq_right c] at e
  by_cases c : w = "--oformat"
  · rw [ite_eq_left c] at e
    split at e
    all_goals
      dsimp only at e
      split at e
      · cases e; exact h
      · obtain ⟨_,no,_⟩ := then_ok e
        exact (invalid_not no).elim
  rw [ite_eq_right c] at e
  by_cases c : w = "--defsym"
  · rw [ite_eq_left c] at e
    obtain ⟨d,_,e⟩ := then_ok e
    split at e
    · cases e; exact h
    · obtain ⟨_,_,e⟩ := then_ok e
      cases e
      exact h
  rw [ite_eq_right c] at e
  by_cases c : w = "--gpsize" ∨ w = "--max-cache-size"
  · rw [ite_eq_left c] at e
    obtain ⟨_,_,e⟩ := then_ok e
    cases e; exact h
  rw [ite_eq_right c] at e
  by_cases c : w = "--hash-size"
  · rw [ite_eq_left c] at e
    obtain ⟨_,_,e⟩ := then_ok e
    split at e
    · exact (invalid_not e).elim
    · cases e; exact h
  rw [ite_eq_right c] at e
  by_cases c : w = "--flto-partition"
  · rw [ite_eq_left c] at e
    cases e; exact h
  rw [ite_eq_right c] at e
  cases e; exact h

theorem plain_tag {s : State} (h : Plain s) {tag : Nat} (x : String) (is : tag ∈ tagKinds) : Plain (tagged_with s tag x) := by
  refine ⟨h.1,h.2.1,fun t m => ?_,h.2.2.2⟩
  have m : t ∈ s.job.loading.tags ++ [(tag,x)] := m
  rcases List.mem_append.mp m with m | m
  · exact h.2.2.1 t m
  · rw [List.mem_singleton.mp m]; exact is

theorem plain {ws : List String} (covered : Covered ws) : ∀ {s t : State}, parse s ws = .ok t → Plain s → Plain t := by
  have note {s : State} (h : Plain s) (n) : Plain (noted s n) := plain_given h _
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
    replace h := note h n
    rw [read] at e
    obtain ⟨u,c,e⟩ := then_ok e
    exact ih e (plain_changed h c)
  | @kept w o _ look _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := read_section (lookup_mem look)
    replace h := note h n
    rw [read] at e
    refine ih e ?_
    cases o <;> exact h
  | @removal w o _ look _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := read_removal (lookup_mem look)
    replace h := note h n
    rw [read] at e
    refine ih e ?_
    cases o <;> exact h
  | @kind w m _ look _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := read_kind (lookup_mem look)
    replace h := note h n
    rw [read] at e
    obtain ⟨u,c,e⟩ := then_ok e
    refine ih e ?_
    have pick {s u : State} {k} (h : Plain s) (c : s.choose k = .ok u) : Plain u := by
      unfold State.choose at c
      split at c
      · exact (invalid_not c).elim
      · cases c; exact h
    cases m <;> simp only [chosen] at c
    case Relocatable =>
      unfold State.partly at c
      split at c
      · exact (invalid_not c).elim
      · cases c; exact h
    all_goals first | (cases c; exact h) | exact pick h c
  | @value w o x _ look _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := read_value (lookup_mem look)
    replace h := note h n
    rw [read] at e
    obtain ⟨u,c,e⟩ := then_ok e
    refine ih e ?_
    cases o
    · cases c; exact h
    · obtain ⟨y,_,c⟩ := then_ok c
      cases c
      exact ⟨nofun,h.2⟩
    · cases c; exact h
    · cases c
      unfold State.add State.addInput
      split <;> exact h
    · obtain ⟨y,_,c⟩ := then_ok c
      cases c
      exact h
    all_goals cases c; exact h
  | @keyword w k _ known _ ih =>
    intro s t e h
    rw [read_keyword known] at e
    refine ih e ?_
    have h : Plain ((noted s "z").link fun j => {j with given := j.given ++ ["-z " ++ (cut w).1]}) := plain_given (note h _) _
    have paged : (∃ size, k = .page size) → (cut w).1 = "max-page-size" := by
      rintro ⟨size,rfl⟩
      cases known with
      | page => rw [cut_page]
      | listed m => exact absurd m (by simp [keywords])
    simp only [keyed]
    have given : (∃ size, k = .page size) → ((noted s "z").link fun j => {j with given := j.given ++ ["-z " ++ (cut w).1]}).job.given.contains
        "-z max-page-size" = true := fun is => by
      have : "-z " ++ (cut w).1 = "-z max-page-size" := by rw [paged is]; decide +kernel
      rw [this]
      exact List.contains_iff_mem.mpr (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    generalize (noted s "z").link _ = u at h given
    cases k with
    | page size => exact ⟨h.1,fun none_ => absurd ((given ⟨size,rfl⟩).symm.trans none_) (by simp),h.2.2⟩
    | switch o _ => cases o <;> exact h
    | feature f => cases f <;> exact h
    | lone _ | ignored _ => simp only [told]; split <;> exact h
    | _ => exact h
  | machine look _ ih =>
    intro s t e h
    rw [read_machine (lookup_mem look)] at e
    exact ih e (note h _)
  | @setting w o _ look _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := read_setting (lookup_mem look)
    replace h := note h n
    rw [read] at e
    refine ih e ?_
    exact plain_setting h
  | @named w o x _ look _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := read_named (lookup_mem look)
    replace h := note h n
    rw [read] at e
    obtain ⟨u,c,e⟩ := then_ok e
    refine ih e ?_
    have named {tag : Nat} (x : String) (is : tag ∈ tagKinds) := plain_tag h x is
    cases o <;> simp only [taken] at c
    case Audit => cases c; exact named _ (by decide)
    case DependencyAudit => cases c; exact named _ (by decide)
    case Auxiliary => cases c; exact named _ (by decide)
    case Filter =>
      cases c
      split
      · exact named _ (by decide)
      · refine plain_tag (s := (noted s n).loading fun l => {l with tags := l.tags.filter (·.1 != 0x7fffffff)}) ?_ _ (by decide)
        exact ⟨h.1,h.2.1,fun t m => h.2.2.1 t (List.mem_of_mem_filter m),h.2.2.2⟩
    case SharedName =>
      cases c
      split
      · split <;> exact h
      · exact h
    case Map =>
      split at c
      · exact (invalid_not c).elim
      · cases c; exact h
    case Architecture =>
      split at c
      · cases c; exact h
      · exact (invalid_not c).elim
    case Required =>
      obtain ⟨y,_,c⟩ := then_ok c
      cases c
      exact h
    case Wrapped =>
      split at c
      · exact (invalid_not c).elim
      · cases c; exact h
    all_goals (cases c; exact h)
  | @choice w x c _ look _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := read_choice look
    replace h := note h n
    rw [read] at e
    obtain ⟨u,made,e⟩ := then_ok e
    exact ih e (plain_choice h made)
  | @request w o _ look _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := CommandRequests.read_request (lookup_mem look)
    replace h := note h n
    rw [read] at e
    obtain ⟨_,made,e⟩ := then_ok e
    obtain rfl := CommandRequests.demanded_ok made
    refine ih e ?_
    cases o with
    | Pages omagic on => cases omagic <;> cases on <;> simp only [CommandRequests.answered] <;> (repeat' split) <;> exact h
    | Hint x => cases x <;> exact h
    | _ => exact h
  | asked named fine _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := CommandRequests.read_asked named
    replace h := note h n
    rw [(read _ _ _ fine).1] at e
    obtain ⟨u,made,e⟩ := then_ok e
    exact ih e (plain_asked h made)
  | package _ ih =>
    intro s t e h
    rw [read_package] at e
    obtain ⟨u,made,e⟩ := then_ok e
    refine ih e ?_
    obtain ⟨_,_,rfl⟩ := packaged_ok made
    exact note h _
  | runpath _ ih =>
    intro s t e h
    rw [read_runpath rfl] at e
    obtain ⟨u,made,e⟩ := then_ok e
    refine ih e ?_
    unfold ran at made
    simp only at made
    split at made <;> cases made <;> exact note h _
  | identity made _ ih => intro s t e h; rw [CommandIdentity.read_identity _ _ _ made] at e; exact ih e (note h _)
  | base named _ _ ih =>
    intro s t e h
    obtain ⟨n,read⟩ := read_base named
    replace h := note h n
    rw [(read _ _ _).2] at e
    obtain ⟨u,made,e⟩ := then_ok e
    exact ih e (plain_based h made)
  | level number _ ih => intro s t e h; rw [read_level number] at e; exact ih e h
  | plugin _ ih => intro s t e h; rw [read_plugin] at e; exact ih e (note h _)
  | hint _ _ ih => intro s t e h; rw [read_hint] at e; exact ih e (note h _)

theorem start_plain : Plain defaults := ⟨fun _ => rfl,fun _ => rfl,nofun,rfl,rfl,rfl⟩

/-- The kind of output after the last step. An executable for which the command names a dynamic linker uses it,
unless the command has `-static`. A PIE without one relocates itself. -/
def settled (s : State) : Kind :=
  if s.job.finish.relocatable then .executable
  else if s.job.kind == .pie && !s.dynamicLinker then .staticPie
  else if s.job.kind == .executable && s.dynamicLinker && s.job.loading.interpreter.isSome &&
    !s.job.given.contains "--static" then .dynamic
  else s.job.kind

/-- The options about the parts that no loader reads. An object file keeps its relocations anyway. -/
def finished (o : LinkFinish.Options) : LinkFinish.Options := {o with emitRelocs := o.emitRelocs && !o.relocatable}

/-- Whether no shared library can join, because -static came first. -/
def fixed (s : State) : Bool :=
  s.leading && s.dynamicLinker && !s.lifted && s.job.kind != .shared &&
    s.job.options.flavor != some .lld

/-- Whether the rules of -shared stay, although the output is of another kind. -/
def left (s : State) : Bool := s.shared && s.job.kind != .shared && s.job.options.flavor != some .lld

/-- Whether -w hides errors. -/
def hushed (s : State) : Bool := s.job.loading.missing.quiet && s.job.options.flavor != some .lld

/-- What the last step says about names without a definition or with several. -/
def loose (s : State) : Loading :=
  let l := if left s then s.job.loading.open else s.job.loading
  if hushed s then l.hushed else if l.missing.fatal && !l.missing.quiet then {l with missing := {l.missing with report := false}} else l

/-- The last step after `--chroot`. -/
def rest (finish : LinkFinish.Options) (s : State) : LinkObjects.ResultOf State := do
  let fixed := s.leading && s.dynamicLinker && !s.lifted && s.job.kind != .shared &&
    s.job.options.flavor != some .lld
  let left := s.shared && s.job.kind != .shared && s.job.options.flavor != some .lld
  let quiet := s.job.loading.missing.quiet && s.job.options.flavor != some .lld
  let s := s.link fun j => {j with
    finish, fixed, loading := if left then j.loading.open else j.loading
    given := j.given ++ (if finish.nameless then [namelessRecords] else []) ++ if left || quiet then ["--unresolved-symbols"] else []}
  let m := s.job.loading.missing
  let s := if quiet then s.loading Loading.hushed else if m.fatal && !m.quiet then s.missing ({· with report := false}) else s
  if s.job.finish.relocatable then
    unless s.job.kind == .executable do invalid "-r conflicts with -shared and -pie"
    return s
  if s.job.kind == .pie && !s.dynamicLinker then return s.kind .staticPie
  if s.job.kind == .executable && s.dynamicLinker && s.job.loading.interpreter.isSome then
    return if s.job.given.contains "--static" then s else s.kind .dynamic
  return s

/-- `--chroot` counts for the version script and the lists of names. -/
def placed (s : State) : State := s.loading fun l => {l with
  versionScript := l.versionScript.map (LinkReference.ScriptSource.below s.job.chroot)
  lists := l.lists.map fun (path,just) => (LinkReference.ScriptSource.below s.job.chroot path,just)}

theorem finish_placed {s t : State} (e : s.finish = .ok t) : ∃ o, s.job.finish.settle = .ok o ∧ rest o (placed s) = .ok t := by
  unfold State.finish at e
  split at e
  · exact (invalid_not e).elim
  cases settle : s.job.finish.settle with
  | error _ => rw [settle] at e; cases e
  | ok o =>
    rw [settle] at e
    exact ⟨o,rfl,e⟩

/-- Without `--chroot` no path changes. -/
theorem finish_plain {s t : State} (plain : s.job.chroot = "") (e : s.finish = .ok t) :
    ∃ o, s.job.finish.settle = .ok o ∧ rest o s = .ok t := by
  have same : LinkReference.ScriptSource.below "" = id := funext fun p => by
    unfold LinkReference.ScriptSource.below
    split
    · exact String.empty_append
    · rfl
  have loaded : placed s = s := by
    unfold placed
    rw [plain,same]
    simp only [State.loading,State.link,Option.map_id]
    rw [show (fun x : String × Bool => (id x.1,x.2)) = id from rfl,List.map_id]
    rfl
  obtain ⟨o,settle,e⟩ := finish_placed e
  rw [loaded] at e
  exact ⟨o,settle,e⟩

theorem rest_job {s t : State} {o : LinkFinish.Options} (settle : s.job.finish.settle = .ok o) (e : rest o s = .ok t) :
    (∃ more, t.job = {s.job with
      kind := settled s, finish := finished s.job.finish, fixed := fixed s, loading := loose s, given := s.job.given ++ more}) ∧
    (s.job.finish.relocatable = true → s.job.kind = .executable) := by
  unfold rest at e
  have o_eq : o = finished s.job.finish := by
    unfold LinkFinish.Options.settle at settle
    split at settle
    · cases settle
    · cases settle
      rfl
  subst o_eq
  let g := s.job.given ++ (if (finished s.job.finish).nameless then [namelessRecords] else []) ++ if left s || hushed s then ["--unresolved-symbols"] else []
  have kept : g.contains "--static" = s.job.given.contains "--static" := by
    have one : [namelessRecords].contains "--static" = false := by decide +kernel
    have two : ["--unresolved-symbols"].contains "--static" = false := by decide +kernel
    unfold g
    rw [List.contains_append,List.contains_append]
    split <;> split <;> simp only [one,two,List.contains_nil,Bool.or_false]
  let v := s.link fun j => {j with
    finish := finished s.job.finish, fixed := fixed s, loading := if left s then j.loading.open else j.loading, given := g}
  let m := v.job.loading.missing
  have parts : (if hushed s then v.loading Loading.hushed else if m.fatal && !m.quiet then v.missing fun m => {m with report := false} else v) =
      {s with job := {s.job with finish := finished s.job.finish, fixed := fixed s, loading := loose s, given := g}} := by
    by_cases w : hushed s = true
    · have is : loose s = v.job.loading.hushed := by unfold loose; exact ite_eq_left w
      rw [is,ite_eq_left w]; rfl
    rw [ite_eq_right w]
    have rest : loose s = if m.fatal && !m.quiet then {v.job.loading with missing := {m with report := false}} else v.job.loading := by
      unfold loose; exact ite_eq_right w
    by_cases c : (m.fatal && !m.quiet) = true
    · have is : loose s = {v.job.loading with missing := {m with report := false}} := rest.trans (ite_eq_left c)
      rw [is,ite_eq_left c]; rfl
    · have is : loose s = v.job.loading := rest.trans (ite_eq_right c)
      rw [is,ite_eq_right c]; rfl
  have named : (loose s).interpreter = s.job.loading.interpreter := by
    unfold loose
    cases left s <;> cases hushed s <;> simp only [Bool.false_eq_true,↓reduceIte] <;> first | rfl | (split <;> rfl)
  have e : (do
      let s := {s with job := {s.job with finish := finished s.job.finish, fixed := fixed s, loading := loose s, given := g}}
      if s.job.finish.relocatable then
        unless s.job.kind == .executable do invalid "-r conflicts with -shared and -pie"
        return s
      if s.job.kind == .pie && !s.dynamicLinker then return s.kind .staticPie
      if s.job.kind == .executable && s.dynamicLinker && s.job.loading.interpreter.isSome then
        return if s.job.given.contains "--static" then s else s.kind .dynamic
      return s : LinkObjects.ResultOf State) = .ok t := by
    rw [← parts]
    exact e
  clear parts settle
  simp only [show (finished s.job.finish).relocatable = s.job.finish.relocatable from rfl,named] at e
  unfold settled
  generalize fixed s = f at e ⊢
  generalize loose s = l' at e ⊢
  rw [← kept]
  clear kept named
  obtain ⟨more,is⟩ : ∃ more, g = s.job.given ++ more := ⟨_,List.append_assoc ..⟩
  rw [is] at e ⊢
  cases r : s.job.finish.relocatable <;> cases k : s.job.kind <;> cases l : s.dynamicLinker <;>
    cases i : s.job.loading.interpreter <;> cases gs : (s.job.given ++ more).contains "--static" <;>
    simp only [r,k,l,i,gs] at e ⊢ <;>
    first
      | exact (invalid_not e).elim
      | (cases e; exact ⟨⟨_,rfl⟩,by simp⟩)

/-- The last step settles only these parts of the job. -/
theorem finish_job {s t : State} (plain : s.job.chroot = "") (e : s.finish = .ok t) :
    (∃ more, t.job = {s.job with
      kind := settled s, finish := finished s.job.finish, fixed := fixed s, loading := loose s, given := s.job.given ++ more}) ∧
    (s.job.finish.relocatable = true → s.job.kind = .executable) := by
  obtain ⟨_,settle,e⟩ := finish_plain plain e
  exact rest_job settle e

/-- What the last step keeps, with `--chroot` too. -/
theorem finish_kept {s t : State} (e : s.finish = .ok t) :
    (∃ more, t.job.given = s.job.given ++ more) ∧ t.job.loading.definitions = s.job.loading.definitions := by
  obtain ⟨_,settle,e⟩ := finish_placed e
  obtain ⟨⟨more,job⟩,_⟩ := rest_job (s := placed s) settle e
  refine ⟨⟨more,by rw [job]; rfl⟩,?_⟩
  rw [job]
  show (loose (placed s)).definitions = (placed s).job.loading.definitions
  unfold loose
  repeat' (first | rfl | split | dsimp only)

#print axioms plain
#print axioms finish_job
end CommandPlain
