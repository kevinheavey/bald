import CommandSettings
import CommandKeywords
import CommandOptions
import Straight

/-! Bald's `Setting::set` and `Named::set` keep both programs alike. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandTables CommandInputs CommandOptions CommandSettings
open bald_args_tables.settings (Setting)
open bald_args_tables.named (Named)
open bald_args_tables.choice (Choice)
namespace CommandNamed
variable {σ : Type} [Foreign σ]

/-- Go past a call with a known result. -/
theorem go {α β : Type} {m : Result α} {x : α} {f : α → Result β} {r : Result β} (e : m = ok x) (k : f x = r) :
    m >>= f = r := by subst e; exact (bind_ok _ _).trans k

/-- An option without an effect on the lists leaves room for as many words. -/
theorem room {b : Bald σ} {k m : Nat} (r : Spare b k m) {b' : Bald σ} (inputs : Room b'.input b'.stack k)
    (dirs : b'.input.lib_dirs = b.input.lib_dirs) (forced : b'.dynamic.args.undefined = b.dynamic.args.undefined)
    (plugins : b'.link.args.plugins = b.link.args.plugins ∧ b'.link.args.plugin_opts = b.link.args.plugin_opts)
    (names : (lengths b',b'.dynamic.args.exclude_libs) = (lengths b,b.dynamic.args.exclude_libs)) : Spare b' k m :=
  ⟨inputs,by rw [dirs]; exact r.dirs,by rw [forced]; exact r.forced,by rw [plugins.1,plugins.2]; exact r.plugins,
    by rw [(Prod.mk.inj names).1,(Prod.mk.inj names).2]; exact r.names⟩

theorem opened {u : bald_args_unresolved.UnresolvedPolicy} {l : LinkReference.Command.Loading} {on : Bool} (h : Undefined u l) :
    ∃ v, bald_args_unresolved.UnresolvedPolicy.set_allow_shlib_undefined u on = ok v ∧
      Undefined v {l with openLibraries := some on} := by
  cases on <;> exact ⟨_,rfl,h.1,rfl⟩

theorem several {d : bald_args_common.MultipleDefinitions} {old : Bool} (h : d = if old then .Allow else .Reject) (on : Bool) :
    ∃ v, bald_args_common.MultipleDefinitions.set_long_option on d = ok v ∧ v = if on then .Allow else .Reject := by
  subst h
  cases old <;> cases on <;>
    simp [bald_args_common.MultipleDefinitions.set_long_option,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      bald_args_common.MultipleDefinitions.Insts.CoreCmpPartialEqMultipleDefinitions.eq,
      Discriminant.read_discriminant,bald_args_common.MultipleDefinitions.read_discriminant]

/-- Whether `--unresolved-symbols` refuses undefined names in objects, and allows them in libraries. -/
def refuses : bald_args_elf.Unresolved → Bool
  | .IgnoreAll | .IgnoreInObjectFiles => false
  | .Default | .ReportAll | .IgnoreInSharedLibs => true

def opens : bald_args_elf.Unresolved → Bool
  | .IgnoreAll | .IgnoreInSharedLibs => true
  | .Default | .ReportAll | .IgnoreInObjectFiles => false

/-- `--unresolved-symbols` replaces both settings. -/
theorem mode_set (u : bald_args_unresolved.UnresolvedPolicy) (s : State) {m : bald_args_elf.Unresolved}
    (known : m ≠ .Default) : ∃ v, bald_args_unresolved.UnresolvedPolicy.set_mode u m = ok v ∧
      Undefined v ((s.undefined (refuses m)).loading ({· with openLibraries := some (opens m)})).job.loading := by
  obtain ⟨o,p⟩ := u
  have set (q : bald_args_unresolved.UnresolvedPolicy) (on : Bool) :
      bald_args_unresolved.UnresolvedPolicy.set_allow_shlib_undefined q on =
        ok {q with libraries := if on then .Ignore else .Report} := by cases on <;> rfl
  cases m
  case Default => exact (known rfl).elim
  all_goals
    cases o <;> (
      apply Exists.intro
      constructor
      · simp only [bald_args_unresolved.UnresolvedPolicy.set_mode,bald_args_unresolved.UnresolvedPolicy.defs,
          bald_args_elf.Unresolved.ignores_shared_libs,bind_ok,Bool.false_eq_true,↓reduceIte,set]
        rfl
      · exact ⟨⟨rfl,rfl⟩,rfl⟩)

/-- `carried%` for an option that changes `finish`, or how the dynamic linker is named. -/
macro "settled% " h:ident f:term:max l:term:max m:term:max : term => `(Carries.mk
  ⟨($h).inputs.argv,($h).inputs.settings,($h).inputs.plain,($h).inputs.saved,($h).inputs.coff,($h).inputs.lib,
    ($h).inputs.matched,($h).inputs.depth,($h).inputs.items⟩
  ⟨($h).elf.1,($h).elf.2.1,($h).elf.2.2⟩ ($h).kind ($h).output ($h).entry ($h).dirs ($h).forced ($h).gc ($h).header $f
  ($h).switches $l $m)

/-- Both programs agree on undefined names after an option that replaces both settings. -/
theorem undefined_carries {s : State} {b : Bald σ} (h : Carries s b) {refuse allow : Bool} {u}
    (same : Undefined u ((s.undefined refuse).loading ({· with openLibraries := some allow})).job.loading) :
    Carries ((s.undefined refuse).loading ({· with openLibraries := some allow}))
      {b with link := {b.link with z := {b.link.z with unresolved := u}}} := by
  -- One step instead of three, which the checks below repeat for each field.
  have e : (s.undefined refuse).loading ({· with openLibraries := some allow}) = {s with job := {s.job with
      loading := {s.job.loading with
        noUndefined := refuse, openLibraries := some allow, missing := {s.job.loading.missing with ignore := !refuse}}}} := rfl
  rw [e] at same ⊢
  clear e
  have old := h.more
  exact carried% h h.switches (More.mk old.flavor old.exports old.tags old.binds old.unique old.strict same old.multiple old.commons
    old.packs old.marks old.origin old.relax old.machine old.root old.paths old.init old.fini old.audit
    old.depaudit old.filter old.auxiliary old.overlooked old.required old.hash old.packed old.orphans
    old.sections old.soname old.dependencies old.standard old.nearby old.report
    old.properties old.retpoline old.page old.stack old.base old.quiet old.fatal old.shown old.listed old.lists old.versions old.definitions old.assigned old.data old.leading old.left old.weak old.visible old.stacked old.lone old.reports old.traced old.starts old.settled)

/-- The flag of a group. -/
theorem group_carries {s : State} {b : Bald σ} (h : Carries s b) :
    Carries (s.mark 0x4) {b with link := {b.link with z := {b.link.z with flags := {b.link.z.flags with
      dt_flags_1 := b.link.z.flags.dt_flags_1 ||| bald_elf_types.DF_1_GROUP}}}} :=
  have old := h.more
  have marks : (b.link.z.flags.dt_flags_1 ||| bald_elf_types.DF_1_GROUP).val = marked (s.mark 0x4).job.loading :=
    (CommandKeywords.mark_bits old.marks).trans (by simp [State.mark,State.loading,State.link,bald_elf_types.DF_1_GROUP])
  carried% h h.switches (More.mk old.flavor old.exports old.tags old.binds old.unique old.strict old.undefined old.multiple
    old.commons old.packs marks old.origin old.relax old.machine old.root old.paths old.init old.fini
    old.audit old.depaudit old.filter old.auxiliary old.overlooked old.required old.hash old.packed
    old.orphans old.sections old.soname old.dependencies old.standard old.nearby old.report
    old.properties old.retpoline old.page old.stack old.base old.quiet old.fatal old.shown old.listed old.lists old.versions old.definitions old.assigned old.data old.leading old.left old.weak old.visible old.stacked old.lone old.reports old.traced old.starts old.settled)

set_option maxHeartbeats 1000000 in
/-- Bald's `Setting::set` keeps the two alike. -/
theorem set_setting (o : Setting) {s : State} {b : Bald σ} (h : Carries s b) :
    ∃ input common layout link dynamic optimization,
      Setting.set o b.input b.common b.layout b.link b.dynamic b.optimization =
        ok (input,common,layout,link,dynamic,optimization) ∧
      Carries (CommandSettings.applied o s) ⟨input,b.stack,common,layout,link,dynamic,b.macho,optimization⟩ ∧
      ∀ {m} k, Spare b k m → Spare (σ := σ) ⟨input,b.stack,common,layout,link,dynamic,b.macho,optimization⟩ k m := by
  have old := h.more
  have finish := h.finish
  cases o with
  | ExportDynamic on =>
    refine ⟨_,_,_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    rfl
  | RunPath on =>
    refine ⟨_,_,_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    simp [CommandSettings.applied,State.output',State.loading,State.link]
  | Symbolic x =>
    cases x
    all_goals
      refine ⟨_,_,_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
      more old
      first | rfl | exact ⟨rfl,rfl⟩
  | UniqueSymbols on =>
    refine ⟨_,_,_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    rfl
  | StrictVersions on =>
    refine ⟨_,_,_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    rfl
  | OpenLibraries on =>
    obtain ⟨u,made,same⟩ := opened (on := on) old.undefined
    refine ⟨_,_,_,_,_,_,go made rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    exact same
  | Defined =>
    obtain ⟨u,made,same⟩ := CommandOptions.defined old.undefined
    refine ⟨_,_,_,_,_,_,go made rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    exact same
  | MultipleDefinitions on =>
    obtain ⟨d,made,same⟩ := several old.multiple on
    cases on
    all_goals
      refine ⟨_,_,_,_,_,_,go made rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
      more old
      exact same
  | ArchiveCommons on =>
    refine ⟨_,_,_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    cases on <;> rfl
  | Relax on =>
    refine ⟨_,_,_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    rfl
  | EmitRelocs =>
    exact ⟨_,_,_,_,_,_,rfl,settled% h (by simp only [CommandSettings.applied,State.finishing,State.link,finish]; rfl) h.loader (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  | NoFolding =>
    exact ⟨_,_,_,_,_,_,rfl,settled% h (by simp only [CommandSettings.applied,State.finishing,State.link,finish]; rfl) h.loader (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  | ReportFolds on =>
    exact ⟨_,_,_,_,_,_,rfl,settled% h (by simp only [CommandSettings.applied,State.finishing,State.link,finish]; rfl) h.loader (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  | NoDynamicLinker =>
    exact ⟨_,_,_,_,_,_,go rfl rfl,settled% h h.finish ⟨h.loader.1,h.loader.2.1,rfl⟩ (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩

  | Group =>
    obtain ⟨u,made,same⟩ := mode_set b.link.z.unresolved (s.mark 0x4) (m := .ReportAll) nofun
    exact ⟨_,_,_,_,_,_,go (x := b.link.z.flags.dt_flags_1 ||| bald_elf_types.DF_1_GROUP) rfl (go made rfl),
      undefined_carries (group_carries h) same,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  | WarnUndefined on =>
    cases on
    all_goals
      refine ⟨_,_,_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
      more old
      rfl
  | PrintMap =>
    exact ⟨_,_,_,_,_,_,rfl,settled% h (by simp only [CommandSettings.applied,State.finishing,State.link,finish]; rfl) h.loader (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  | NoStandardLibraries =>
    refine ⟨_,_,_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    rfl
  | SecurePlt => exact ⟨_,_,_,_,_,_,rfl,h,fun _ r => r⟩

/-! What Bald makes of a name. -/

theorem tag_add (l : LinkReference.Command.Loading) (n m : Nat) (x : String) :
    tagged {l with tags := l.tags ++ [(n,x)]} m = if n = m then tagged l m ++ [x] else tagged l m := by
  by_cases e : n = m <;> simp [tagged,List.filter_append,e]

theorem name_made (x : Str) : ∃ z, bald_script_name.Name.Insts.CoreConvertFromShared0Str.from x = ok z ∧ z.val = x.val := by
  obtain ⟨z,copied,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 x (fun _ _ => rfl))
  refine ⟨z,?_,by rw [same]; rfl⟩
  unfold bald_script_name.Name.Insts.CoreConvertFromShared0Str.from
  refine (bind_ok (x : Slice Std.U8) _).trans ?_
  simp only [copied,bind_ok]

theorem empty_ok (v : Str) : core.str.Str.is_empty v = ok v.val.isEmpty := by simp [core.str.Str.is_empty]

/-- The path that Bald makes of a word. -/
theorem path_made (x : Str) : core.convert.IntoFrom.into (std.path.PathBuf.Insts.CoreConvertFromShared0T
    Str.Insts.CoreConvertAsRefOsStr) x = ok x.val := by
  simp [core.convert.IntoFrom.into,std.path.PathBuf.Insts.CoreConvertFromShared0T.from,Str.Insts.CoreConvertAsRefOsStr.as_ref]

theorem lld_none {b : Bald σ} {s : State} (h : Carries s b) : bald_args_output_mode.OutputMode.lld b.common.mode = ok false := by
  obtain ⟨g,mode,_⟩ := h.kind
  simp [mode,bald_args_output_mode.OutputMode.lld]

/-- Room for the other lists after one of them has grown. -/
macro "grown " r:ident v:term:max : tactic => `(tactic| (
  refine ⟨?_,($r).names.2⟩
  have all := ($r).names.1
  simp only [lengths,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at all ⊢
  try simp only [$v:term,List.length_append,List.length_singleton]
  omega))

set_option maxHeartbeats 1000000 in
/-- Bald's `Named::set` keeps the two alike. -/
theorem set_named (o : Named) {s t : State} {b : Bald σ} {k m : Nat} (h : Carries s b) (r : Spare b (k+1) m) {x : Str}
    {w : String} (text : Text x w) (e : taken o s w = .ok t) :
    ∃ common layout link dynamic,
      Named.set o x b.common b.layout b.link b.dynamic = ok (common,layout,link,dynamic) ∧
      Carries t ⟨b.input,b.stack,common,layout,link,dynamic,b.macho,b.optimization⟩ ∧
      Spare (σ := σ) ⟨b.input,b.stack,common,layout,link,dynamic,b.macho,b.optimization⟩ k m := by
  have old := h.more
  have finish := h.finish
  have made : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str x = ok w := text
  have less := r.less (Nat.le_succ k)
  have fits : ∀ n ∈ lengths b, n < U32.max := fun n m => by have := r.names.1 n m; omega
  simp only [lengths,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at fits
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,_⟩ := fits
  cases o with
  | RunPath =>
    cases e
    obtain ⟨v,pushed,val⟩ := push_ok b.common.args.rpath w f1
    refine ⟨_,_,_,_,go made (go pushed rfl),carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · more old
      simp only [val,← old.paths]; rfl
    · grown r val
  | LinkPath =>
    cases e
    obtain ⟨v,pushed,val⟩ := push_ok b.dynamic.args.rpath_link w f2
    refine ⟨_,_,_,_,go made (go pushed rfl),carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · more old
      simp only [val,← old.nearby]; rfl
    · grown r val
  | Initializer =>
    cases e
    refine ⟨_,_,_,_,go made rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
    more old
    rfl
  | Finalizer =>
    cases e
    refine ⟨_,_,_,_,go made rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
    more old
    rfl
  | Audit =>
    cases e
    obtain ⟨v,pushed,val⟩ := push_ok b.dynamic.args.audit w f3
    refine ⟨_,_,_,_,go made (go pushed rfl),carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · more old
      · exact (tag_add _ 0x6ffffefc 0x6ffffefc w).trans (by simp [val,old.audit])
      · exact (tag_add _ 0x6ffffefc 0x6ffffefb w).trans (by simp [old.depaudit])
      · exact (tag_add _ 0x6ffffefc 0x7fffffff w).trans (by simp [old.filter])
      · exact (tag_add _ 0x6ffffefc 0x7ffffffd w).trans (by simp [old.auxiliary])
    · grown r val
  | DependencyAudit =>
    cases e
    obtain ⟨v,pushed,val⟩ := push_ok b.dynamic.args.depaudit w f4
    refine ⟨_,_,_,_,go made (go pushed rfl),carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · more old
      · exact (tag_add _ 0x6ffffefb 0x6ffffefc w).trans (by simp [old.audit])
      · exact (tag_add _ 0x6ffffefb 0x6ffffefb w).trans (by simp [val,old.depaudit])
      · exact (tag_add _ 0x6ffffefb 0x7fffffff w).trans (by simp [old.filter])
      · exact (tag_add _ 0x6ffffefb 0x7ffffffd w).trans (by simp [old.auxiliary])
    · grown r val
  | Auxiliary =>
    cases e
    obtain ⟨v,pushed,val⟩ := push_ok b.dynamic.args.auxiliary w f6
    refine ⟨_,_,_,_,go made (go pushed rfl),carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · more old
      · exact (tag_add _ 0x7ffffffd 0x6ffffefc w).trans (by simp [old.audit])
      · exact (tag_add _ 0x7ffffffd 0x6ffffefb w).trans (by simp [old.depaudit])
      · exact (tag_add _ 0x7ffffffd 0x7fffffff w).trans (by simp [old.filter])
      · exact (tag_add _ 0x7ffffffd 0x7ffffffd w).trans (by simp [val,old.auxiliary])
    · grown r val
  | Filter =>
    have gnu : (s.job.options.flavor == some .lld) = false := by rw [old.flavor]; rfl
    simp only [taken,gnu,Bool.false_eq_true,↓reduceIte] at e
    cases e
    obtain ⟨g,mode,_⟩ := h.kind
    have lld : bald_args_output_mode.OutputMode.lld b.common.mode = ok false := by
      simp [mode,bald_args_output_mode.OutputMode.lld]
    obtain ⟨v,pushed,val⟩ := push_ok (alloc.vec.Vec.new String) w (by simp; rw [U32.max_eq]; omega)
    have filtered : bald_args_state.ElfDynamicState.push_filter b.dynamic x false =
        ok {b.dynamic with args := {b.dynamic.args with filter := v}} := by
      simp only [bald_args_state.ElfDynamicState.push_filter,Bool.false_eq_true,↓reduceIte,alloc.vec.Vec.clear,bind_ok]
      exact go made (go pushed rfl)
    refine ⟨_,_,_,_,go lld (go filtered rfl),carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · have others {m : Nat} (ne : m ≠ 0x7fffffff) {l : LinkReference.Command.Loading} :
          tagged {l with tags := l.tags.filter (·.1 != 0x7fffffff)} m = tagged l m := by
        simp only [tagged,List.filter_filter]
        congr 2
        funext p
        by_cases e : p.1 = m <;> simp [e,ne]
      have none_ {l : LinkReference.Command.Loading} :
          tagged {l with tags := l.tags.filter (·.1 != 0x7fffffff)} 0x7fffffff = [] := by
        simp only [tagged,List.filter_filter,List.map_eq_nil_iff,List.filter_eq_nil_iff]
        intro p _
        by_cases e : p.1 = 0x7fffffff <;> simp [e]
      more old
      · exact (tag_add _ 0x7fffffff 0x6ffffefc w).trans (by
          simp only [Nat.reduceEqDiff,↓reduceIte]; exact (others (by decide)).trans old.audit)
      · exact (tag_add _ 0x7fffffff 0x6ffffefb w).trans (by
          simp only [Nat.reduceEqDiff,↓reduceIte]; exact (others (by decide)).trans old.depaudit)
      · exact (tag_add _ 0x7fffffff 0x7fffffff w).trans (by
          simp only [↓reduceIte,val]; exact congrArg (· ++ [w]) none_)
      · exact (tag_add _ 0x7fffffff 0x7ffffffd w).trans (by
          simp only [Nat.reduceEqDiff,↓reduceIte]; exact (others (by decide)).trans old.auxiliary)
    · have one : v.val = [w] := by simpa using val
      grown r one
  | SystemRoot =>
    cases e
    have path : core.convert.IntoFrom.into (std.path.PathBuf.Insts.CoreConvertFromShared0T
        Str.Insts.CoreConvertAsRefOsStr) x = ok x.val := by
      simp [core.convert.IntoFrom.into,std.path.PathBuf.Insts.CoreConvertFromShared0T.from,Str.Insts.CoreConvertAsRefOsStr.as_ref]
    refine ⟨_,_,_,_,go path rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
    more old
    exact ⟨w,⟨x,text,rfl⟩,rfl⟩
  | Overlooked =>
    cases e
    obtain ⟨v,pushed,val⟩ := push_ok b.link.args.ignore_unresolved w f7
    refine ⟨_,_,_,_,go made (go pushed rfl),carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · more old
      simp only [val,← old.overlooked]
      simp [State.missing,State.loading,State.link]
    · grown r val
  | Required =>
    obtain ⟨n,valid,e⟩ := then_ok e
    cases e
    obtain ⟨z,named,same⟩ := name_made x
    obtain ⟨v,pushed,val⟩ := push_ok b.dynamic.args.require_defined w f8
    obtain ⟨u,also,more_⟩ := push_ok b.dynamic.args.undefined z (by have := r.forced; omega)
    have forced : List.Forall₂ Symbol u.val (s.job.options.forced ++ [n]) := by
      rw [more_]
      refine List.rel_append h.forced (.cons ?_ .nil)
      simpa only [Symbol,same] using symbol_bytes valid text
    refine ⟨_,_,_,_,go made (go pushed (go named (go also rfl))),Carries.mk
      ⟨h.inputs.argv,h.inputs.settings,h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,h.inputs.matched,
        h.inputs.depth,h.inputs.items⟩ ⟨h.elf.1,h.elf.2.1,h.elf.2.2⟩ h.kind h.output h.entry h.dirs forced h.gc h.header
      h.finish h.switches h.loader ?_,⟨less.inputs,less.dirs,?_,less.plugins,?_⟩⟩
    · more old
      simp only [val,← old.required]; rfl
    · have := r.forced
      simp only [more_,List.length_append,List.length_singleton]; omega
    · grown r val
  | Unfolded =>
    cases e
    obtain ⟨v,pushed,val⟩ := push_ok b.layout.args.keep_unique w f9
    refine ⟨_,_,_,_,go made (go pushed rfl),settled% h ?_ h.loader (kept% old),⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · simp only [State.finishing,State.link,finish,finishing,val,List.map_append]; rfl
    · grown r val
  | SharedName =>
    have size := (congrArg List.length text.bytes).trans (List.length_map _)
    have empty : core.str.Str.is_empty x = ok w.isEmpty := by
      rw [empty_ok x]
      refine congrArg ok ?_
      rw [Bool.eq_iff_iff,List.isEmpty_iff,String.isEmpty_iff,← String.utf8ByteSize_eq_zero_iff,← List.length_eq_zero_iff,← size]
      simp [← String.size_toByteArray]
    simp only [taken] at e
    cases none_ : w.isEmpty
    · simp only [none_,Bool.false_eq_true,↓reduceIte] at e
      cases e
      have same : Carries (s.loading ({· with soname := some w})) ⟨b.input,b.stack,{b.common with args := {b.common.args with
          soname := some w}},b.layout,{b.link with reports := {b.link.reports with nameless := false}},b.dynamic,b.macho,b.optimization⟩ := by
        refine carried% h h.switches ?_
        more old
        rfl
      refine ⟨_,_,_,_,go (x := (_,_)) ?_ rfl,same,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
      simp only [bald_args_tables.named.name_library,empty,none_,bind_ok,Bool.false_eq_true,↓reduceIte,made]
    · have gnu : (s.job.options.flavor == some .lld) = false := by rw [old.flavor]; rfl
      simp only [none_,gnu,Bool.false_eq_true,↓reduceIte] at e
      cases e
      have kept (reports : bald_args_exports.Reports) (same : reports = {b.link.reports with
          nameless := reports.nameless, kept_names := reports.kept_names}) :
          Carries s ⟨b.input,b.stack,b.common,b.layout,{b.link with reports},b.dynamic,b.macho,b.optimization⟩ := by
        rw [same]
        exact carried% h h.switches (kept% old)
      cases named : b.common.args.soname with
      | none =>
        refine ⟨_,_,_,_,go (x := (b.common,{b.link with reports := {b.link.reports with nameless := true}})) ?_ rfl,
          kept _ rfl,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
        simp only [bald_args_tables.named.name_library,empty,none_,bind_ok,↓reduceIte,lld_none h,Bool.false_eq_true,named,
          core.option.Option.is_none,Option.isNone_none]
      | some old_ =>
        cases quiet : b.common.args.no_warnings
        · obtain ⟨v,pushed,val⟩ := push_ok b.link.reports.kept_names b.common.args.fatal_warnings
            (by have := r.names.1 b.link.reports.kept_names.val.length (by simp [lengths]); omega)
          refine ⟨_,_,_,_,go (x := (b.common,{b.link with reports := {b.link.reports with kept_names := v}})) ?_ rfl,
            kept _ rfl,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
          · simp only [bald_args_tables.named.name_library,empty,none_,bind_ok,↓reduceIte,lld_none h,Bool.false_eq_true,named,
              core.option.Option.is_none,Option.isNone_some,quiet,pushed]
          · grown r val
        · refine ⟨_,_,_,_,go (x := (b.common,b.link)) ?_ rfl,kept _ rfl,less⟩
          simp only [bald_args_tables.named.name_library,empty,none_,bind_ok,↓reduceIte,lld_none h,Bool.false_eq_true,named,
            core.option.Option.is_none,Option.isNone_some,quiet]
  | Dependencies =>
    cases e
    have same : Carries (s.link ({· with dependencies := some w})) ⟨b.input,b.stack,{b.common with args := {b.common.args with
        dependency_file := some x.val}},b.layout,b.link,b.dynamic,b.macho,b.optimization⟩ := by
      refine carried% h h.switches ?_
      more old
      exact congrArg some (named_text text).symm
    cases empty : x.val.isEmpty
    · refine ⟨_,_,_,_,go (empty_ok x) ?_,same,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
      simp only [empty,Bool.false_eq_true,↓reduceIte]
      exact go (path_made x) rfl
    · refine ⟨_,_,_,_,go (empty_ok x) ?_,same,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
      simp only [empty,↓reduceIte]
      refine go (lld_none h) ?_
      simp only [Bool.false_eq_true,↓reduceIte]
      exact go (path_made x) rfl
  | Map =>
    simp only [taken] at e
    split at e
    · exact (invalid_not e).elim
    rename_i full
    cases e
    have some_ : x.val.isEmpty = false := by
      rw [Bool.eq_false_iff]
      intro no
      have b := text.bytes
      rw [List.isEmpty_iff.mp no] at b
      refine full (String.isEmpty_iff.mpr (String.toByteArray_inj.mp (ByteArray.ext ?_)))
      exact Array.toList_inj.mp (by simpa using b)
    have made : bald_args_tables.named.select_map_file b.common x =
        ok {b.common with args := {b.common.args with map_file := some x.val}, empty_map_file := false, print_map := false} := by
      unfold bald_args_tables.named.select_map_file
      refine go (lld_none h) ?_
      simp only [Bool.false_eq_true,↓reduceIte]
      refine go (empty_ok x) ?_
      simp only [some_,Bool.false_eq_true,↓reduceIte]
      exact go (x := some x.val) (go (path_made x) rfl) rfl
    refine ⟨_,_,_,_,go made rfl,settled% h ?_ h.loader (kept% old),⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
    simp only [State.finishing,State.link,finish,finishing,Option.map_some,named_text text]; rfl
  | Traced =>
    cases e
    obtain ⟨v,pushed,val⟩ := push_ok b.link.reports.traced w
      (by have := r.names.1 b.link.reports.traced.val.length (by simp [lengths]); omega)
    refine ⟨_,_,_,_,go made (go pushed rfl),carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · more old
      simp only [val,← old.traced]; rfl
    · grown r val
  | Architecture =>
    simp only [taken] at e
    split at e
    · cases e
      exact ⟨_,_,_,_,rfl,h,less⟩
    · exact (invalid_not e).elim
  | Wrapped =>
    simp only [taken] at e
    split at e
    · exact (invalid_not e).elim
    cases e
    obtain ⟨v,pushed,val⟩ := push_ok b.dynamic.args.wrap w f10
    refine ⟨_,_,_,_,go made (go pushed rfl),settled% h ?_ h.loader (kept% old),⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · simp only [State.finishing,State.link,finish,finishing,val,List.map_append]; rfl
    · grown r val

/-- Bald's `machine::set` selects the reference's machine. -/
theorem set_machine {w arch bare} (m : (w,arch,bare) ∈ targets) {a : Str} (t : Text a w) {s : State} {b : Bald σ}
    (h : Carries s b) : ∃ common optimization,
      bald_args_tables.machine.set a b.common b.optimization = ok (true,common,optimization) ∧
      Carries (s.link ({· with machine := some (code arch)})) {b with common, optimization} ∧
      ∀ {m} k, Spare b k m → Spare {b with common, optimization} k m := by
  have small : ∀ r ∈ targets, r.1.toByteArray.size ≤ U32.max := by
    have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
    have : ∀ r ∈ targets, r.1.toByteArray.size ≤ 64 := by simp only [targets,List.forall_mem_cons]; decide +kernel
    exact fun r m => (this r m).trans max
  have all : ∀ r ∈ targets, targets.lookup r.1 = some r.2 := by
    simp only [targets,List.forall_mem_cons]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,nofun⟩
  have found : bald_args_tables.machine.target a = ok (some (arch,bare)) := by
    rw [parse_target,CommandRead.pick_text small t,all _ m]
  have old := h.more
  refine ⟨_,_,go found (go (x := decide (a = str "elf32ppc")) (by rw [← toStr_str]; rfl) rfl),carried% h h.switches ?_,
    fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  more old
  rfl

/-- Bald's `choice::set` keeps the two alike. -/
theorem set_choice (c : Choice) {s t : State} {b : Bald σ} (h : Carries s b) (e : chose c s = .ok t) :
    ∃ input common layout link, Choice.set c b.input b.common b.layout b.link = ok (input,common,layout,link) ∧
      Carries t {b with input, common, layout, link} ∧ ∀ {m} k, Spare b k m → Spare {b with input, common, layout, link} k m := by
  have old := h.more
  have finish := h.finish
  cases c with
  | Folding m =>
    cases e
    exact ⟨_,_,_,_,rfl,settled% h (by simp only [State.finishing,State.link,finish]; rfl) h.loader (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  | Hash x =>
    cases e
    refine ⟨_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    rfl
  | Orphans x =>
    cases e
    refine ⟨_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    rfl
  | Undefined m =>
    cases m with
    | Default => cases e
    | IgnoreAll =>
      cases e
      obtain ⟨u,made,same⟩ := mode_set b.link.z.unresolved s (m := .IgnoreAll) nofun
      exact ⟨_,_,_,_,go made rfl,undefined_carries h same,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    | ReportAll =>
      cases e
      obtain ⟨u,made,same⟩ := mode_set b.link.z.unresolved s (m := .ReportAll) nofun
      exact ⟨_,_,_,_,go made rfl,undefined_carries h same,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    | IgnoreInObjectFiles =>
      cases e
      obtain ⟨u,made,same⟩ := mode_set b.link.z.unresolved s (m := .IgnoreInObjectFiles) nofun
      exact ⟨_,_,_,_,go made rfl,undefined_carries h same,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    | IgnoreInSharedLibs =>
      cases e
      obtain ⟨u,made,same⟩ := mode_set b.link.z.unresolved s (m := .IgnoreInSharedLibs) nofun
      exact ⟨_,_,_,_,go made rfl,undefined_carries h same,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  | Identity x =>
    cases e
    cases x
    all_goals
      exact ⟨_,_,_,_,rfl,settled% h (by simp only [State.finishing,State.link,finish]; rfl) h.loader (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  | Compression x =>
    cases x with
    | Zstd => cases e
    | None =>
      cases e
      exact ⟨_,_,_,_,rfl,settled% h (by simp only [State.finishing,State.link,finish]; rfl) h.loader (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    | Zlib =>
      cases e
      exact ⟨_,_,_,_,rfl,settled% h (by simp only [State.finishing,State.link,finish]; rfl) h.loader (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  | Mangled on =>
    cases e
    exact ⟨_,_,_,_,rfl,carried% h h.switches (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  | Commons order =>
    cases order with
    | None => cases e
    | _ =>
      cases e
      exact ⟨_,_,_,_,rfl,carried% h h.switches (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  | Sections order =>
    cases order <;> cases e <;>
      exact ⟨_,_,_,_,rfl,carried% h h.switches (by more old; rfl),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  | Base address =>
    cases e
    refine ⟨_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    rfl
  | Text address =>
    cases e
    obtain ⟨t0,d0,b0,row,h1,h2,h3,h4⟩ := old.starts
    obtain ⟨starts,made,val⟩ := Straight.result (Array.update_spec b.layout.args.control.short_segment_starts 0#usize (some address)
      (by simp))
    refine ⟨_,_,_,_,go made rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    refine ⟨some address,d0,b0,by simp [val,row],by change List.lookup ".text" ((".text",address.val)::s.job.loading.starts) = _; simp,by change List.lookup ".data" ((".text",address.val)::s.job.loading.starts) = _; simp [List.lookup,h2],by change List.lookup ".bss" ((".text",address.val)::s.job.loading.starts) = _; simp [List.lookup,h3],?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · simp
    · exact h4 x m
  | Data address =>
    cases e
    obtain ⟨t0,d0,b0,row,h1,h2,h3,h4⟩ := old.starts
    obtain ⟨starts,made,val⟩ := Straight.result (Array.update_spec b.layout.args.control.short_segment_starts 1#usize (some address)
      (by simp))
    refine ⟨_,_,_,_,go made rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    refine ⟨t0,some address,b0,by simp [val,row],by change List.lookup ".text" ((".data",address.val)::s.job.loading.starts) = _; simp [List.lookup,h1],by change List.lookup ".data" ((".data",address.val)::s.job.loading.starts) = _; simp,by change List.lookup ".bss" ((".data",address.val)::s.job.loading.starts) = _; simp [List.lookup,h3],?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · simp
    · exact h4 x m
  | Bss address =>
    cases e
    obtain ⟨t0,d0,b0,row,h1,h2,h3,h4⟩ := old.starts
    obtain ⟨starts,made,val⟩ := Straight.result (Array.update_spec b.layout.args.control.short_segment_starts 2#usize (some address)
      (by simp))
    refine ⟨_,_,_,_,go made rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    refine ⟨t0,d0,some address,by simp [val,row],by change List.lookup ".text" ((".bss",address.val)::s.job.loading.starts) = _; simp [List.lookup,h1],by change List.lookup ".data" ((".bss",address.val)::s.job.loading.starts) = _; simp [List.lookup,h2],by change List.lookup ".bss" ((".bss",address.val)::s.job.loading.starts) = _; simp,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · simp
    · exact h4 x m
  | Packing on =>
    cases e
    cases on
    all_goals
      refine ⟨_,_,_,_,rfl,Carries.mk ⟨h.inputs.argv,h.inputs.settings,h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,
        h.inputs.matched,h.inputs.depth,h.inputs.items⟩ ⟨h.elf.1,h.elf.2.1,nofun⟩ h.kind h.output h.entry h.dirs h.forced
        h.gc h.header h.finish h.switches h.loader ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
      more old
      rfl

/-- `step` applies a setting. -/
theorem took_setting {a : Str} {ws : List Str} {b : Bald σ} {o} {s : State} (h : Carries s b) (n1 : pick scopes a = none)
    (n2 : pick sections a = none) (n4 : pick removals a = none) (free : Free a) (p : pick settings a = some o) :
    ∃ b', Took a ws b ws b' ∧ Carries (CommandSettings.applied o s) b' ∧ ∀ {m} k, Spare b k m → Spare b' k m := by
  obtain ⟨input,common,layout,link,dynamic,optimization,made,same,room⟩ := set_setting o h
  refine ⟨_,fun it j reads => ⟨j,reads,?_⟩,same,room⟩
  simp [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,toStr_str,free.1,free.2.1,free.2.2.1,
    free.2.2.2,parse_setting,p,made]

/-- `step` takes the name after one of these options. -/
theorem took_named {a x : Str} {w : String} {ws : List Str} {b : Bald σ} {o} {s t : State} {k : Nat} (h : Carries s b)
    (r : Spare b (k+1) m) (n1 : pick scopes a = none) (n2 : pick sections a = none) (n4 : pick removals a = none) (free : Free a)
    (n6 : pick settings a = none) (p : pick names a = some o) (text : Text x w)
    (e : taken o s w = .ok t) :
    ∃ b', Took a (x::ws) b ws b' ∧ Carries t b' ∧ Spare b' k m := by
  obtain ⟨common,layout,link,dynamic,made,same,room⟩ := set_named o h r text e
  refine ⟨_,fun it j reads => ?_,same,room⟩
  obtain ⟨j',step,rest⟩ := reads_next reads
  refine ⟨j',rest,?_⟩
  simp [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,toStr_str,free.1,free.2.1,free.2.2.1,
    free.2.2.2,parse_setting,n6,parse_named,p,step,made]

#print axioms took_setting
#print axioms took_named
#print axioms set_machine
#print axioms set_setting
#print axioms set_named
#print axioms set_choice
end CommandNamed
