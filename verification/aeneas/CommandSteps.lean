import Args

/-! The steps of the parser after the last word, `bald_args_finish::finish`, for a GNU ELF command without a script. What such a command needs from files or
for messages is in `Rest`, whose functions are arbitrary. They get only the parts of the state that they may change, so all other options stay
(`View`). -/
open Aeneas Aeneas.Std Result
open bald_args bald_args_finish
namespace CommandSteps
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] {R : Type}

/-- The options that must stay, and what decides which steps run. -/
structure View (σ : Type) [Foreign σ] where
  soname : Option String
  entry : bald_args_common.EntryPoint
  init : Option String
  paths : alloc.vec.Vec String
  base : Option U64
  fatal : Bool
  hidden : Bool
  thumb : Option String
  mode : bald_args_output_mode.State
  power : Bool
  header : Bool
  magic : bald_args_elf.Magic
  order : alloc.vec.Vec bald_layout_control.OrderToken
  sorting : bald_args_elf.SectionOrder
  given : Bool
  linker : String
  hash : bald_args_elf.HashStyle
  gc : Bool
  fragment : Option (bald_script_sections.Sections (σ := σ))
  link : bald_args_elf.LinkingArgs
  z : bald_args_state.ZOptions
  reports : bald_args_unresolved.DiagnosticPolicy
  dynamic : bald_args_elf.DynamicArgs (σ := σ)
  explicit : Bool
  exprs : alloc.vec.Vec (String × String)
  ordered : alloc.vec.Vec (bald_args_state.DefsymKind × Usize)
  metal : Bool
  format : Option bald_args_elf_formats.RawFormat
  sections : Option (bald_script_sections.Sections (σ := σ))
  replaces : Bool
  called : Option bald_script_name.Name
  startup : Option std.path.PathBuf
  events : alloc.vec.Vec bald_script_types.OutputFormatEvent
  targets : List String

def view (s : bald_args_state.ParseState (σ := σ)) : View σ where
  soname := s.common.args.soname
  entry := s.common.args.entry
  init := s.common.args.init
  paths := s.common.args.rpath
  base := s.common.args.image_base
  fatal := s.common.args.fatal_warnings
  hidden := s.common.args.no_warnings
  thumb := s.common.args.thumb_entry
  mode := s.common.mode
  power := s.common.generic_ppc
  header := s.elf_layout.args.eh_frame_hdr
  magic := s.elf_layout.args.magic
  order := s.elf_layout.args.control.section_order
  sorting := s.elf_layout.args.section_order
  given := s.elf_layout.args.dynamic_linker_given
  linker := s.elf_layout.args.dynamic_linker
  hash := s.elf_layout.args.hash_style
  gc := s.elf_layout.args.gc_sections
  fragment := s.elf_layout.args.section_ordering_script
  link := {s.elf_link.args with incremental := false, gc_report := .Disabled}
  z := s.elf_link.z
  reports := s.elf_link.unresolved_diagnostics
  dynamic := {s.elf_dynamic.args with version_script := none}
  explicit := s.elf_dynamic.dynamic_list_explicit
  exprs := s.elf_dynamic.defsym_exprs
  ordered := s.elf_dynamic.defsym_order
  metal := s.optimization.args.arm.bare_metal
  format := s.optimization.args.oformat
  sections := s.script.script_sections
  replaces := s.script.search_dirs.2
  called := s.script.script_entry
  startup := s.script.startup_file
  events := s.script.format_events
  targets := s.script.script_targets.val

/-- GNU's `--oformat` for an ELF format fills in `targets`, after they decided what they decide. -/
def View.past (v : View σ) : View σ := {v with targets := []}

/-- A command without a script, without options for another machine than x86-64, and with `--defsym` only for numbers. -/
structure Simple (v : View σ) : Prop where
  gnu : ∃ g, v.mode = .Gnu g
  thumb : v.thumb = none
  power : v.power = false
  metal : v.metal = false
  fragment : v.fragment = none
  exprs : v.exprs.val = []
  ordered : v.ordered.val = []
  aliases : v.dynamic.defsym_aliases.val = []
  format : v.format = none
  sections : v.sections = none
  replaces : v.replaces = false
  called : v.called = none
  startup : v.startup = none
  events : v.events.val = []

theorem bound {A B : Type} {x : Result A} {f : A → Result B} {y : B} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all

theorem of_ok {A : Type} {x y : A} (h : ok x = (ok y : Result A)) : x = y := by simpa using h

/-- The run ends here. -/
macro "ends " h:ident : tactic => `(tactic| (replace $h := of_ok $h; cases $h:ident))

theorem empty_run {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty v = ok (v.val.isEmpty) := by
  cases h : v.val <;> simp [alloc.vec.Vec.is_empty,h]

theorem modes {m : bald_args_output_mode.State} (gnu : ∃ g, m = .Gnu g) : bald_args_output_mode.OutputMode.lld m = ok false := by
  obtain ⟨g,rfl⟩ := gnu
  rfl

section steps
variable {I : Rest (σ := σ) R} {s t : bald_args_state.ParseState (σ := σ)} {r r' : R}

theorem thumb_same (h : (view s).thumb = none) (run : thumb I s r = ok (t,r')) : t = s := by
  replace h : s.common.args.thumb_entry = none := h
  simp [thumb,h] at run
  exact run.1.symm

theorem formats_same {g : Grammar} (h : g.gnu = true) {o} (run : formats I s g r = ok (o,t,r')) : t = s := by
  simp [formats,h] at run
  exact run.2.1.symm

theorem start_same (h : (view s).startup = none) (run : start I s r = ok (t,r')) : t = s := by
  replace h : s.script.startup_file = none := h
  simp [start,h] at run
  exact run.1.symm

theorem name_image_view (run : name_image s = ok t) : view t = view s := by
  unfold name_image at run
  split at run
  · ends run; rfl
  · cases h : s.script.output_from_script <;> simp [h,core.option.Option.take] at run <;> cases run <;> rfl

theorem power_same (h : (view s).power = false) {l p} (run : power_base s l p = ok t) : t = s := by
  replace h : s.common.generic_ppc = false := h
  simp [power_base,h] at run
  exact run.symm

theorem metal_same (h : (view s).metal = false) {p} (run : bare_metal I s false p r = ok (t,r')) : t = s := by
  replace h : s.optimization.args.arm.bare_metal = false := h
  simp [bare_metal,h] at run
  exact run.1.symm

theorem define_view (v : Simple (view s)) {o} (run : define I s false r = ok (o,t,r')) : view t = view s := by
  have h1 : s.script.script_sections = none := v.sections
  have h2 : s.elf_dynamic.defsym_exprs.val = [] := v.exprs
  have h3 : s.elf_dynamic.args.defsym_aliases.val = [] := v.aliases
  have h4 : s.elf_dynamic.defsym_order.val = [] := v.ordered
  have own : scripted s false = ok false := by
    simp [scripted,h1,empty_run,h2,h3,h4]
  unfold define at run
  rw [own] at run
  obtain ⟨_,e,run⟩ := bound run
  obtain rfl := of_ok e
  simp only [Bool.false_eq_true,ite_false] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  ends run
  rfl

theorem arrange_view (h : (view s).sections = none) {o} (run : arrange I s false r = ok (o,t,r')) : view t = view s := by
  replace h : s.script.script_sections = none := h
  simp only [arrange,h,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  ends run
  simp only [view,h]

theorem target_view (run : bald_args_finish.target s = ok t) : (view t).past = (view s).past := by
  unfold bald_args_finish.target at run
  split at run
  · ends run; rfl
  · obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    ends run
    rfl

theorem format_view (v : Simple (view s)) (none_ : (view s).targets = []) {o} (run : format I s false r = ok (o,t,r')) :
    (view t).past = (view s).past := by
  have h1 : s.script.script_sections = none := v.sections
  have h2 : s.script.search_dirs.2 = false := v.replaces
  have h3 : s.script.script_targets.val = [] := none_
  have h4 : s.script.format_events.val = [] := v.events
  have h5 : s.optimization.args.oformat = none := v.format
  have own : formatted s = ok false := by
    unfold formatted
    generalize s.script.search_dirs = d at h2
    obtain ⟨_,_⟩ := d
    cases h2
    simp [h1,h3,h4,empty_run]
  unfold format at run
  rw [own] at run
  obtain ⟨_,e,run⟩ := bound run
  obtain rfl := of_ok e
  simp only [Bool.false_eq_true,ite_false] at run
  obtain ⟨f,is,run⟩ := bound run
  obtain rfl : f = none := by rw [h5] at is; split at is <;> exact (of_ok is).symm
  simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false] at run
  obtain ⟨u,run',run⟩ := bound run
  ends run
  rw [target_view run']
  simp only [view,View.past,h5]

theorem static_inputs_view {p} (run : static_inputs I s p r = ok (t,r')) : view t = view s := by
  unfold static_inputs at run
  split at run
  · obtain ⟨⟨_,_⟩,_,run⟩ := bound run
    ends run; rfl
  · ends run; rfl

theorem replaced_run (h : s.script.script_sections = none) : replaced I s r = ok (false,r) := by
  simp [replaced,h]

theorem frame_header_same (v : Simple (view s)) (run : frame_header I s r = ok (t,r')) : t = s := by
  have h1 : s.script.script_sections = none := v.sections
  have h2 : s.optimization.args.oformat = none := v.format
  simp [frame_header,h2,replaced_run h1] at run
  exact run.1.symm

theorem safe_thunks_view {o} (run : safe_thunks I s r = ok (o,t,r')) : view t = view s := by
  unfold safe_thunks at run
  cases h : s.common.icf <;> rw [h] at run <;> obtain ⟨_,e,run⟩ := bound run <;> obtain rfl := of_ok e <;>
    simp only [Bool.false_eq_true,ite_false,ite_true] at run
  · ends run; rfl
  · obtain ⟨⟨_,_,_⟩,_,run⟩ := bound run
    ends run; rfl

theorem script_entry_same (v : Simple (view s)) (run : script_entry I s r = ok (t,r')) : t = s := by
  have h1 : s.script.script_sections = none := v.sections
  have h2 : s.script.script_entry = none := v.called
  simp [script_entry,h1,h2] at run
  exact run.1.symm

theorem versions_view {l o} (run : versions I s l r = ok (o,t,r')) : view t = view s := by
  unfold versions at run
  obtain ⟨b,_,run⟩ := bound run
  split at run
  · split at run
    · obtain ⟨⟨_,_⟩,_,run⟩ := bound run
      ends run; rfl
    · ends run; rfl
  · obtain ⟨⟨_,_⟩,_,run⟩ := bound run
    obtain ⟨⟨q,_⟩,_,run⟩ := bound run
    obtain ⟨_,e,run⟩ := bound run
    rcases q with q | q <;> obtain rfl := of_ok e <;> dsimp only at run
    · split at run
      · simp only [core.option.Option.take] at run
        obtain ⟨⟨_,_⟩,_,run⟩ := bound run
        ends run; rfl
      · ends run; rfl
    · obtain ⟨_,_,run⟩ := bound run
      ends run; rfl

theorem name_outputs_view {d} (run : name_outputs I s r = ok (d,t,r')) : view t = view s := by
  unfold name_outputs at run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  simp only [core.option.Option.take] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨⟨⟨_,_⟩,_⟩,_,run⟩ := bound run
  ends run
  rfl

/-- A step followed by `?`. If it failed, then so did the whole run. -/
theorem tried {A E Y : Type} {q : core.result.Result A E} {k : core.ops.control_flow.ControlFlow (core.result.Result Never E) A → Result Y} {y : Y}
    (run : (core.result.Result.Insts.CoreOpsTry.branch q >>= k) = ok y) (fails : ∀ e, k (.Break (.Err e)) ≠ ok y) :
    ∃ v, q = .Ok v ∧ k (.Continue v) = ok y := by
  obtain ⟨w,e,run⟩ := bound run
  cases q with
  | Ok v => obtain rfl := of_ok e; exact ⟨v,rfl,run⟩
  | Err x => obtain rfl := of_ok e; exact absurd run (fails x)

macro "went " h:ident : tactic => `(tactic| (
  replace $h := tried $h (by
    intro e; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame])
  obtain ⟨_,rfl,$h⟩ := $h:ident
  dsimp only at $h:ident))

theorem Simple.of_past {v w : View σ} (e : w.past = v.past) (h : Simple v) : Simple w := by
  have : w = {v with targets := w.targets} := by
    cases v; cases w
    simp only [View.past,View.mk.injEq] at e ⊢
    tauto
  rw [this]
  exact { h with }

/-- **All steps of `settle` keep the options.** The build ID is the one that the words asked for. -/
theorem settle_view (v : Simple (view s)) (none_ : (view s).targets = []) {id d} (run : settle I s r = ok (.Ok (id,d),t,r')) :
    (view t).past = (view s).past ∧ bald_args_build_id.Selection.resolve s.elf_layout.build_id = ok (.Ok id) := by
  unfold settle at run
  rw [show bald_args_output_mode.OutputMode.lld s.common.mode = ok false from modes v.gnu] at run
  obtain ⟨_,e,run⟩ := bound run
  obtain rfl := of_ok e
  obtain ⟨partly,_,run⟩ := bound run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  obtain ⟨⟨q,_⟩,_,run⟩ := bound run
  went run
  obtain ⟨⟨chosen,_⟩,took,run⟩ := bound run
  have same : chosen = s.elf_layout.build_id := by
    unfold core.mem.take at took
    obtain ⟨_,_,took⟩ := bound took
    ends took; rfl
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨q,found,run⟩ := bound run
  rcases q with q | q <;> dsimp only at run
  case Err =>
    obtain ⟨⟨_,_⟩,_,run⟩ := bound run
    ends run
  obtain ⟨⟨t1,_⟩,h1,run⟩ := bound run
  have e1 := start_same (by exact v.startup) h1
  have h1 : view t1 = view s := by rw [e1]; rfl
  obtain ⟨t2,h2,run⟩ := bound run
  have h2 : view t2 = view s := (name_image_view h2).trans h1
  obtain ⟨t3,h3,run⟩ := bound run
  have h3 : view t3 = view s := (congrArg view (power_same (by rw [h2]; exact v.power) h3)).trans h2
  obtain ⟨⟨t4,_⟩,h4,run⟩ := bound run
  have h4 : view t4 = view s := (congrArg view (metal_same (by rw [h3]; exact v.metal) h4)).trans h3
  obtain ⟨⟨_,t5,_⟩,h5,run⟩ := bound run
  have h5 : view t5 = view s := (define_view (by rw [h4]; exact v) h5).trans h4
  went run
  obtain ⟨⟨_,_,_,_,_⟩,_,run⟩ := bound run
  went run
  obtain ⟨⟨_,t6,_⟩,h6,run⟩ := bound run
  have e6 := arrange_view (by exact (congrArg View.sections h5).trans v.sections) h6
  have h6 : view t6 = view s := e6.trans h5
  went run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  went run
  obtain ⟨⟨_,t7,_⟩,h7,run⟩ := bound run
  have h7 : (view t7).past = (view s).past := (format_view (by rw [h6]; exact v) (by rw [h6]; exact none_) h7).trans (congrArg _ h6)
  went run
  obtain ⟨⟨t8,_⟩,h8,run⟩ := bound run
  have h8 : (view t8).past = (view s).past := (congrArg _ (static_inputs_view h8)).trans h7
  obtain ⟨⟨t9,_⟩,h9,run⟩ := bound run
  have h9 : (view t9).past = (view s).past := (congrArg (fun x => (view x).past) (frame_header_same (.of_past h8 v) h9)).trans h8
  obtain ⟨⟨_,t10,_⟩,h10,run⟩ := bound run
  have h10 : (view t10).past = (view s).past := (congrArg _ (safe_thunks_view h10)).trans h9
  went run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  went run
  obtain ⟨⟨t11,_⟩,h11,run⟩ := bound run
  have h11 : (view t11).past = (view s).past := (congrArg (fun x => (view x).past) (script_entry_same (.of_past h10 v) h11)).trans h10
  obtain ⟨⟨_,t12,_⟩,h12,run⟩ := bound run
  have h12 : (view t12).past = (view s).past := (congrArg _ (versions_view h12)).trans h11
  went run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  went run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  obtain ⟨⟨_,t13,_⟩,h13,run⟩ := bound run
  ends run
  exact ⟨(congrArg _ (name_outputs_view h13)).trans h12,by rw [← same]; exact found⟩

theorem begin_same (v : Simple (view s)) {g : Grammar} (gnu : g.gnu = true) {q} (run : begin I s g r = ok (q,t,r')) : t = s := by
  unfold begin at run
  replace run := bound run; obtain ⟨⟨t1,_⟩,h1,run⟩ := run
  obtain rfl := thumb_same v.thumb h1
  replace run := bound run; obtain ⟨⟨q1,t2,_⟩,h2,run⟩ := run
  obtain rfl := formats_same gnu h2
  have q1 : q1 = .Ok () := by simp [formats,gnu] at h2; exact h2.1.symm
  subst q1
  replace run := bound run; obtain ⟨_,e,run⟩ := run
  obtain rfl := of_ok e
  dsimp only at run
  replace run := bound run; obtain ⟨⟨q2,_⟩,_,run⟩ := run
  replace run := bound run; obtain ⟨_,e,run⟩ := run
  rcases q2 with _ | _ <;> obtain rfl := of_ok e <;> dsimp only at run
  · rw [show bald_args_output_mode.OutputMode.lld t2.common.mode = ok false from modes v.gnu] at run
    replace run := bound run; obtain ⟨_,e,run⟩ := run
    obtain rfl := of_ok e
    simp only [Bool.false_eq_true,ite_false] at run
    ends run
    rfl
  · replace run := bound run; obtain ⟨_,_,run⟩ := run
    ends run
    rfl

theorem patchable_view (run : patchable I s r = ok (t,r')) : view t = view s ∧ t.elf_layout = s.elf_layout := by
  unfold patchable at run
  replace run := bound run; obtain ⟨⟨q,_⟩,_,run⟩ := run
  cases q <;> dsimp only at run <;> ends run <;> exact ⟨rfl,rfl⟩

theorem name_map_view (run : name_map I s r = ok (t,r')) : view t = view s := by
  unfold name_map at run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  split at run
  · ends run; rfl
  split at run
  · ends run; rfl
  cases h : s.common.args.map_file <;> simp only [core.option.Option.take,h] at run
  · ends run; rfl
  · replace run := bound run; obtain ⟨_,_,run⟩ := run
    replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
    ends run; rfl

/-- `enter` calls `require_entry` for a GNU ELF command. -/
theorem enter_run (gnu : ∃ g, (view s).mode = .Gnu g) {g : Grammar} (elf : g.elf = true) (run : enter I s g r = ok (t,r')) :
    ∃ address replaced d, bald_args_plain.finish.require_entry s.common s.elf_dynamic address replaced = ok d ∧ t = {s with elf_dynamic := d} := by
  unfold enter at run
  rw [show bald_args_output_mode.OutputMode.lld s.common.mode = ok false from modes gnu] at run
  simp only [elf,ite_true] at run
  replace run := bound run; obtain ⟨_,e,run⟩ := run
  obtain rfl := of_ok e
  simp only [Bool.false_eq_true,ite_false] at run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨_,a⟩,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨b,_⟩,_,run⟩ := run
  replace run := bound run; obtain ⟨d,made,run⟩ := run
  ends run
  exact ⟨a,b,d,made,rfl⟩

/-- Without `--section-ordering-file`, only the name of an import library is new at the end. -/
theorem complete_run {e f : bald_args_elf.ElfArgs (σ := σ)} {p} (none_ : e.layout.section_ordering_script = none)
    (run : complete I e p r = ok (.Ok (),f,r')) : ∃ o, f = {e with linking := {e.linking with out_implib := o}} := by
  unfold complete at run
  simp only [none_,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false] at run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  went run
  split at run
  · replace run := bound run; obtain ⟨⟨o,_⟩,_,run⟩ := run
    ends run; exact ⟨o,rfl⟩
  split at run
  · ends run; exact ⟨e.linking.out_implib,rfl⟩
  · replace run := bound run; obtain ⟨⟨o,_⟩,_,run⟩ := run
    ends run; exact ⟨o,rfl⟩

/-- What `finish` returns, from a state `t` with the options of the first one. -/
structure Ends (s t : bald_args_state.ParseState (σ := σ)) (out : Finished (σ := σ)) : Prop where
  same : (view t).past = (view s).past
  runs : ∃ (id : _) (address replaced macho left lib : Bool) (d : _) (kind : _) (files : _) (names : _) (icf : _) (threads : _) (opt : _) (elf : _)
      (debug : _) (hash : _) (dirs : _) (errors : _) (o : _),
    bald_args_build_id.Selection.resolve s.elf_layout.build_id = ok (.Ok id) ∧
    bald_args_plain.finish.require_entry t.common t.elf_dynamic address replaced = ok d ∧
    bald_args_output_mode.OutputMode.resolve t.common.mode macho = ok (.Ok kind) ∧
    (do let saw ← bald_args_output_mode.OutputMode.saw_shared t.common.mode
        if saw then do
          let b ← bald_args_output_mode.OutputMode.shared t.common.mode
          ok (!b)
        else ok false) = ok left ∧
    bald_args_plain.finish.common_args t.common.args t.common.mode t.elf_link.z files names icf threads = ok out.common ∧
    bald_args_build_elf.build_elf_args {
      build_id := id, lld := false, elf_layout := t.elf_layout, elf_link := t.elf_link, elf_dynamic := d, diagnostics := t.diagnostics
      script := t.script, optimization := opt} (kind,left) debug hash dirs t.input.link_static t.input.as_needed = ok (.Ok elf) ∧
    (elf.layout.section_ordering_script = none → out.elf = {elf with linking :=
      {elf.linking with lld_bracket_error := errors, lld_options := lib, out_implib := o}})

/-- **The parser's last steps keep the options.** -/
theorem finish_view (v : Simple (view s)) (none_ : (view s).targets = []) {g : Grammar} (gnu : g.gnu = true) (elf : g.elf = true) {out}
    (run : finish I s g r = ok (.Ok out,r')) : ∃ t, Ends s t out := by
  unfold finish at run
  replace run := bound run; obtain ⟨⟨_,t1,_⟩,h1,run⟩ := run
  obtain rfl := begin_same v gnu h1
  went run
  replace run := bound run; obtain ⟨saw,l0,run⟩ := run
  replace run := bound run; obtain ⟨left,l1,run⟩ := run
  replace run := bound run; obtain ⟨⟨t2,_⟩,h2,run⟩ := run
  obtain ⟨h2,layout⟩ := patchable_view h2
  replace run := bound run; obtain ⟨⟨q,t3,_⟩,h3,run⟩ := run
  obtain ⟨⟨id,named⟩,rfl,run'⟩ := tried run (by
    intro e; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame])
  replace run := run'
  clear run'
  dsimp only at run
  obtain ⟨h3,found⟩ := settle_view (by rw [h2]; exact v) (by rw [h2]; exact none_) h3
  replace run := bound run; obtain ⟨⟨t4,_⟩,h4,run⟩ := run
  have h4 : (view t4).past = (view t1).past := ((congrArg _ (name_map_view h4)).trans h3).trans (congrArg _ h2)
  replace run := bound run; obtain ⟨⟨t5,_⟩,h5,run⟩ := run
  obtain ⟨address,replaced,d,entered,rfl⟩ := enter_run (Simple.of_past h4 v).gnu elf h5
  replace run := bound run; obtain ⟨macho,_,run⟩ := run
  replace run := bound run; obtain ⟨kind,resolved,run⟩ := run
  cases kind <;> dsimp only at run
  case Err =>
    replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
    ends run
  rename_i kind
  replace run := bound run; obtain ⟨⟨_,_,_⟩,_,run⟩ := run
  went run
  -- `build`
  unfold build at run
  dsimp only at run
  rw [show bald_args_output_mode.OutputMode.lld t4.common.mode = ok false from modes (Simple.of_past h4 v).gnu] at run
  replace run := bound run; obtain ⟨_,e,run⟩ := run
  obtain rfl := of_ok e
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨icf,_,run⟩ := run
  replace run := bound run; obtain ⟨threads,_,run⟩ := run
  replace run := bound run; obtain ⟨image,_,run⟩ := run
  replace run := bound run; obtain ⟨common,shared,run⟩ := run
  replace run := bound run; obtain ⟨q,built,run⟩ := run
  obtain ⟨made,rfl,run'⟩ := tried run (by
    intro e; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame])
  replace run := run'
  clear run'
  dsimp only at run
  replace run := bound run; obtain ⟨errors,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨q,last,_⟩,h6,run⟩ := run
  obtain ⟨⟨⟩,rfl,run'⟩ := tried run (by
    intro e; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame])
  replace run := run'
  clear run'
  dsimp only at run
  ends run
  have hands : ∃ o, made.layout.section_ordering_script = none → last = {made with linking :=
      {made.linking with lld_bracket_error := errors, lld_options := t4.input.lld_options, out_implib := o}} := by
    by_cases c : made.layout.section_ordering_script = none
    · obtain ⟨o,all⟩ := complete_run (by exact c) h6
      exact ⟨o,fun _ => all⟩
    · exact ⟨none,fun h => absurd h c⟩
  obtain ⟨o,hands⟩ := hands
  refine ⟨t4,h4,id,address,replaced,macho,left,_,d,kind,_,_,icf,threads,_,made,_,_,_,errors,o,?_,entered,resolved,?_,shared,built,hands⟩
  · rw [← layout]; exact found
  · rw [show t4.common.mode = t1.common.mode from congrArg View.mode h4,l0]
    simpa using l1
end steps
#print axioms frame_header_same
#print axioms define_view
#print axioms enter_run
#print axioms settle_view
#print axioms finish_view
end CommandSteps
