import ArgsParseA
import Straight
import CliByteBoundary

/-! The options that decide what an ELF link writes, where it looks for libraries and which undefined references stop it.
Any run of them, with libraries and `--push-state` between, does what a small machine of flags does. -/
open Aeneas Aeneas.Std Result
namespace bald_args_parse_a
open bald_args_elf bald_args_output_mode bald_args_unresolved bald_args_state bald_args_plain
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ]

inductive Token where
  | partial_ | shared | pie | executable | static | archive | dynamic
  | reportAll | ignoreAll | ignoreObjects | ignoreLibraries | defs | undefs | allowLibrary | disallowLibrary
  | warn | error | keep | fatal | nonfatal | quiet
  | push | pop | library (kind : bald_args_common.InputKind)

/-- What the options so far ask for. `none` leaves a policy to the kind of output. -/
structure Model where
  shared : Bool := false
  pie : Bool := false
  relocatable : Bool := false
  sharedSeen : Bool := false
  archives : Bool := false
  saved : List Bool := []
  operands : List Bool := []
  objects : Option Bool := none
  libraries : Option Bool := none
  warn : Bool := false
  keep : Bool := false
  quiet : Bool := false
  fatal : Bool := false

/-- One option. GNU ld refuses a second kind of output next to `-r` at once, and LLD waits for the end of the command. -/
def Model.next (lld : Bool) (m : Model) : Token → Option Model
  | .executable => some (if lld then { m with pie := false } else { m with shared := false, pie := false, relocatable := false })
  | .shared =>
    if lld then some { m with shared := true, sharedSeen := true }
    else if m.relocatable then none else some { m with shared := true, pie := false, sharedSeen := true }
  | .pie =>
    if lld then some { m with pie := true }
    else if m.relocatable then none else some { m with shared := false, pie := true }
  | .partial_ =>
    if lld then some { m with relocatable := true }
    else if m.shared || m.pie then none else some { m with relocatable := true, archives := true }
  | .static | .archive => some { m with archives := true }
  | .dynamic => some { m with archives := false }
  | .reportAll => some { m with objects := some true, libraries := some true }
  | .ignoreAll => some { m with objects := some false, libraries := some false }
  | .ignoreObjects => some { m with objects := some false, libraries := some true }
  | .ignoreLibraries => some { m with objects := some true, libraries := some false }
  | .defs => some { m with objects := some true }
  | .undefs => some { m with objects := some false }
  | .allowLibrary => some { m with libraries := some false }
  | .disallowLibrary => some { m with libraries := some true }
  | .warn => some { m with warn := true }
  | .error => some { m with warn := false }
  | .keep => some { m with keep := true }
  | .fatal => some { m with fatal := true }
  | .nonfatal => some { m with fatal := false }
  | .quiet => some (if lld then { m with quiet := true } else { m with quiet := true, keep := true, fatal := false })
  | .push => some { m with saved := m.archives :: m.saved }
  | .pop => match m.saved with
    | [] => none
    | archives :: saved => some { m with archives, saved }
  | .library _ => some { m with operands := m.operands ++ [m.archives] }

/-- The parts of the driver's state that these options reach. -/
structure World where
  mode : OutputMode
  settings : link_mode.Settings
  policy : UnresolvedPolicy
  diagnostics : DiagnosticPolicy
  fatal : Bool
  quiet : Bool
  input : InputState
  stack : alloc.vec.Vec SavedInputState

/-- No words follow, so no option can take one. -/
def noWords : core.iter.traits.iterator.Iterator Unit Str := { next := fun _ => ok (none,()) }

/-- An output or search option, as `link_mode::route` and `apply` handle it. -/
def select (w : World) (word : Str) : Result (Option World) := do
  let (route,mode,_) ← link_mode.route noWords w.mode word () false false false
  match route with
  | some (.Switch request (.Ok _)) =>
    let (_,mode,settings) ← link_mode.settle mode { w.settings with link_static := w.input.link_static }
      ⟨false,false,w.input.inputs.val.isEmpty⟩ request
    ok (some { w with mode, settings, input := { w.input with link_static := settings.link_static } })
  | _ => ok none

/-- A diagnostic option, as `unresolved_action::apply` handles it. -/
def report (lld : Bool) (w : World) (word : Str) : Result (Option World) := do
  let (effects,diagnostics,fatal,quiet) ← unresolved_action.settle w.diagnostics w.fatal w.quiet ⟨lld,false,w.quiet,false⟩ word
  ok (effects.map fun _ => { w with diagnostics, fatal, quiet })

def step (lld : Bool) (w : World) : Token → Result (Option World)
  | .partial_ => select w (toStr "-r")
  | .shared => select w (toStr "-shared")
  | .pie => select w (toStr "-pie")
  | .executable => select w (toStr "-no-pie")
  | .static => select w (toStr "-static")
  | .archive => select w (toStr "-Bstatic")
  | .dynamic => select w (toStr "-Bdynamic")
  | .reportAll => do let policy ← w.policy.set_mode .ReportAll; ok (some { w with policy })
  | .ignoreAll => do let policy ← w.policy.set_mode .IgnoreAll; ok (some { w with policy })
  | .ignoreObjects => do let policy ← w.policy.set_mode .IgnoreInObjectFiles; ok (some { w with policy })
  | .ignoreLibraries => do let policy ← w.policy.set_mode .IgnoreInSharedLibs; ok (some { w with policy })
  | .defs => do let policy ← w.policy.set_defs; ok (some { w with policy })
  | .undefs => do let policy ← w.policy.set_undefs; ok (some { w with policy })
  | .allowLibrary => do let policy ← w.policy.set_allow_shlib_undefined true; ok (some { w with policy })
  | .disallowLibrary => do let policy ← w.policy.set_allow_shlib_undefined false; ok (some { w with policy })
  -- `bald_args_tables::settings::Setting::set` only assigns the severity.
  | .warn => ok (some { w with diagnostics := { w.diagnostics with severity := .Warning } })
  | .error => ok (some { w with diagnostics := { w.diagnostics with severity := .Error } })
  | .keep => report lld w (toStr "--noinhibit-exec")
  | .fatal => report lld w (toStr "--fatal-warnings")
  | .nonfatal => report lld w (toStr "--no-fatal-warnings")
  | .quiet => report lld w (toStr "-w")
  | .push => do let stack ← w.input.push_state w.stack; ok (some { w with stack })
  | .pop => do
    let (popped,input,stack) ← w.input.pop_state w.stack
    ok (if popped then some { w with input, stack } else none)
  | .library kind => do let input ← w.input.push kind; ok (some { w with input })

def wants : Preference → Option Bool
  | .Inherit => none
  | .Report => some true
  | .Ignore => some false

def kindOf (lld : Bool) (m : Model) : OutputMode :=
  if lld then .Lld ⟨m.shared,m.pie,m.relocatable⟩
  else .Gnu (if m.shared then .Shared else if m.pie then .Pie m.sharedSeen else if m.relocatable then .Relocatable m.sharedSeen
    else .Executable m.sharedSeen)

/-- Kinds of output that the frontend can hold at once, and what GNU's `-w` implies. -/
def Model.Valid (lld : Bool) (m : Model) : Prop :=
  if lld then m.shared = m.sharedSeen
  else (m.shared → m.sharedSeen) ∧ ¬ (m.shared ∧ m.pie) ∧ ¬ (m.shared ∧ m.relocatable) ∧ ¬ (m.pie ∧ m.relocatable) ∧
    (m.quiet → m.keep)

structure Represents (lld : Bool) (w : World) (m : Model) : Prop where
  valid : m.Valid lld
  mode : w.mode = kindOf lld m
  archives : w.input.link_static = m.archives
  operands : w.input.inputs.val.map (·.link_static) = m.operands
  saved : w.stack.val.map (·.link_static) = m.saved.reverse
  objects : ∃ p, UnresolvedPolicy.impl.objects w.policy = ok p ∧ wants p = m.objects
  libraries : wants w.policy.libraries = m.libraries
  warn : w.diagnostics = ⟨if m.warn then .Warning else .Error,m.keep⟩
  fatal : w.fatal = m.fatal
  quiet : w.quiet = m.quiet

open bald_args_spelling.link_mode in
theorem parses :
    LinkMode.parse (toStr "-r") = ok (some (.Relocatable false)) ∧ LinkMode.parse (toStr "-shared") = ok (some (.Shared false)) ∧
    LinkMode.parse (toStr "-pie") = ok (some .Pie) ∧ LinkMode.parse (toStr "-no-pie") = ok (some .Executable) ∧
    LinkMode.parse (toStr "-static") = ok (some .Static) ∧ LinkMode.parse (toStr "-Bstatic") = ok (some .Archive) ∧
    LinkMode.parse (toStr "-Bdynamic") = ok (some .Dynamic) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [LinkMode.parse,CliNumeric.identical]

/-- Every kind that a switch can ask for, from any valid state. -/
theorem selects {lld : Bool} {m : Model} (valid : m.Valid lld) (kind : OutputKind) (token : Token)
    (is : token = match kind with | .Executable => .executable | .Pie => .pie | .Shared => .shared | .Relocatable => .partial_) :
    ∃ r mode, OutputMode.select (kindOf lld m) kind false = ok (r,mode) ∧ match m.next lld token with
      | none => ∃ e, r = .Err e
      | some m' => r = .Ok () ∧ mode = kindOf lld m' ∧ m'.Valid lld := by
  subst is
  obtain ⟨shared,pie,relocatable,seen,_,_,_,_,_,_,keep,quiet,_⟩ := m
  cases lld <;> cases shared <;> cases pie <;> cases relocatable <;> cases seen <;>
    simp [Model.Valid] at valid <;> cases kind <;>
    simp_all [kindOf,OutputMode.select,Gnu.select,Gnu.was_shared,Gnu.kind,Model.next,Model.Valid,OutputKind.is_pie]

theorem mode_lld (lld : Bool) (m : Model) : OutputMode.lld (kindOf lld m) = ok lld := by
  cases lld <;> simp [kindOf,OutputMode.lld]

theorem mode_requests {lld : Bool} {m : Model} (valid : m.Valid lld) :
    OutputMode.requests (kindOf lld m) = ok ⟨m.shared,m.pie,m.relocatable⟩ := by
  obtain ⟨shared,pie,relocatable,seen,_,_,_,_,_,_,keep,quiet,_⟩ := m
  cases lld <;> cases shared <;> cases pie <;> cases relocatable <;>
    simp_all [Model.Valid,kindOf,OutputMode.requests,Gnu.kind,OutputKind.is_pie,OutputKind.is_shared,OutputKind.is_relocatable]

theorem mode_relocatable {lld : Bool} {m : Model} (valid : m.Valid lld) :
    OutputMode.relocatable (kindOf lld m) = ok m.relocatable := by
  simp [OutputMode.relocatable,mode_requests valid]

theorem mode_seen {lld : Bool} {m : Model} (valid : m.Valid lld) : OutputMode.saw_shared (kindOf lld m) = ok m.sharedSeen := by
  obtain ⟨shared,pie,relocatable,seen,_,_,_,_,_,_,keep,quiet,_⟩ := m
  cases lld <;> cases shared <;> cases pie <;> cases relocatable <;>
    simp_all [Model.Valid,kindOf,OutputMode.saw_shared,Gnu.was_shared]

theorem made_exact (input : InputState) (kind : bald_args_common.InputKind) :
    ∃ i, InputState.input false input kind = ok i ∧ i.link_static = input.link_static := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨grouping,_,⟨position,_,_,_⟩,lazy_⟩,_,_⟩ := input
  cases grouping <;> cases position <;> cases lazy_ <;>
    simp [InputState.input,bald_args_brackets.InputGroups.lazy,bald_args_brackets.InputGroups.operand_group,
      bald_args_brackets.Position.lazy,bald_args_brackets.InputGroups.group,bald_args_brackets.InputGroups.grouped,
      bald_args_brackets.scan.Ordinal.get,bald_args_brackets.Position.grouped] <;> (repeat' split) <;> simp

theorem step_exact {lld : Bool} {w : World} {m : Model} (h : Represents lld w m) (t : Token)
    (room : w.stack.val.length < Usize.max ∧ w.input.inputs.val.length < Usize.max) :
    match m.next lld t with
    | none => step lld w t = ok none
    | some m' => ∃ w', step lld w t = ok (some w') ∧ Represents lld w' m' := by
  obtain ⟨valid,mode,archives,operands,saved,objects,libraries,warn,fatal,quiet⟩ := h
  obtain ⟨mode_,settings,policy,diagnostics,fatal_,quiet_,input,stack⟩ := w
  simp only at mode archives operands saved objects libraries warn fatal quiet room
  subst mode warn fatal quiet
  obtain ⟨pr,ps,pp,pe,pst,pa,pd⟩ := parses
  cases t with
  | static =>
    simp only [Model.next]
    refine ⟨_,by simp [step,select,link_mode.route,link_mode.dispatch,pst,link_mode.settle,mode_relocatable valid]; rfl,?_⟩
    exact ⟨valid,rfl,rfl,operands,saved,objects,libraries,rfl,rfl,rfl⟩
  | archive =>
    simp only [Model.next]
    cases lld <;>
      refine ⟨_,by simp [step,select,link_mode.route,link_mode.dispatch,pa,link_mode.settle,mode_lld]; rfl,?_⟩ <;>
      exact ⟨valid,rfl,rfl,operands,saved,objects,libraries,rfl,rfl,rfl⟩
  | dynamic =>
    simp only [Model.next]
    refine ⟨_,by simp [step,select,link_mode.route,link_mode.dispatch,pd,link_mode.settle,mode_lld]; rfl,?_⟩
    exact ⟨valid,rfl,rfl,operands,saved,objects,libraries,rfl,rfl,rfl⟩
  | partial_ =>
    obtain ⟨r,mode,run,is⟩ := selects valid .Relocatable _ rfl
    simp only at is
    cases next : m.next lld .partial_ with
    | none =>
      rw [next] at is
      obtain ⟨e,rfl⟩ := is
      simp [step,select,link_mode.route,link_mode.dispatch,pr,run]
    | some m' =>
      rw [next] at is
      obtain ⟨rfl,rfl,valid'⟩ := is
      cases lld <;> simp [Model.next] at next <;>
        first | (obtain ⟨_,_,rfl⟩ := next) | (obtain ⟨_,rfl⟩ := next) | subst next
      all_goals
        refine ⟨_,by simp [step,select,link_mode.route,link_mode.dispatch,pr,run,link_mode.settle,mode_lld]; rfl,?_⟩
        exact ⟨valid',rfl,by first | rfl | exact archives,operands,saved,objects,libraries,rfl,rfl,rfl⟩
  | shared =>
    obtain ⟨r,mode,run,is⟩ := selects valid .Shared _ rfl
    simp only at is
    cases next : m.next lld .shared with
    | none =>
      rw [next] at is
      obtain ⟨e,rfl⟩ := is
      simp [step,select,link_mode.route,link_mode.dispatch,ps,run]
    | some m' =>
      rw [next] at is
      obtain ⟨rfl,rfl,valid'⟩ := is
      cases lld <;> simp [Model.next] at next <;>
        first | (obtain ⟨_,_,rfl⟩ := next) | (obtain ⟨_,rfl⟩ := next) | subst next
      all_goals
        refine ⟨_,by simp [step,select,link_mode.route,link_mode.dispatch,ps,run,link_mode.settle,mode_lld]; rfl,?_⟩
        exact ⟨valid',rfl,by first | rfl | exact archives,operands,saved,objects,libraries,rfl,rfl,rfl⟩
  | pie =>
    obtain ⟨r,mode,run,is⟩ := selects valid .Pie _ rfl
    simp only at is
    cases next : m.next lld .pie with
    | none =>
      rw [next] at is
      obtain ⟨e,rfl⟩ := is
      simp [step,select,link_mode.route,link_mode.dispatch,pp,run]
    | some m' =>
      rw [next] at is
      obtain ⟨rfl,rfl,valid'⟩ := is
      cases lld <;> simp [Model.next] at next <;>
        first | (obtain ⟨_,_,rfl⟩ := next) | (obtain ⟨_,rfl⟩ := next) | subst next
      all_goals
        refine ⟨_,by simp [step,select,link_mode.route,link_mode.dispatch,pp,run,link_mode.settle,mode_lld]; rfl,?_⟩
        exact ⟨valid',rfl,by first | rfl | exact archives,operands,saved,objects,libraries,rfl,rfl,rfl⟩
  | executable =>
    obtain ⟨r,mode,run,is⟩ := selects valid .Executable _ rfl
    simp only at is
    cases next : m.next lld .executable with
    | none =>
      rw [next] at is
      obtain ⟨e,rfl⟩ := is
      simp [step,select,link_mode.route,link_mode.dispatch,pe,run]
    | some m' =>
      rw [next] at is
      obtain ⟨rfl,rfl,valid'⟩ := is
      cases lld <;> simp [Model.next] at next <;>
        first | (obtain ⟨_,_,rfl⟩ := next) | (obtain ⟨_,rfl⟩ := next) | subst next
      all_goals
        refine ⟨_,by simp [step,select,link_mode.route,link_mode.dispatch,pe,run,link_mode.settle,mode_lld]; rfl,?_⟩
        exact ⟨valid',rfl,by first | rfl | exact archives,operands,saved,objects,libraries,rfl,rfl,rfl⟩
  | reportAll =>
    simp only [Model.next]
    obtain ⟨o,l⟩ := policy
    cases o <;> refine ⟨_,by simp [step,UnresolvedPolicy.set_mode,UnresolvedPolicy.set_defs,UnresolvedPolicy.set_undefs,
      UnresolvedPolicy.set_allow_shlib_undefined,UnresolvedPolicy.defs,Unresolved.ignores_shared_libs]; rfl,?_⟩ <;>
      exact ⟨valid,rfl,archives,operands,saved,by first | exact objects | exact ⟨_,rfl,rfl⟩,by first | exact libraries | rfl,rfl,rfl,rfl⟩
  | ignoreAll =>
    simp only [Model.next]
    obtain ⟨o,l⟩ := policy
    cases o <;> refine ⟨_,by simp [step,UnresolvedPolicy.set_mode,UnresolvedPolicy.set_defs,UnresolvedPolicy.set_undefs,
      UnresolvedPolicy.set_allow_shlib_undefined,UnresolvedPolicy.defs,Unresolved.ignores_shared_libs]; rfl,?_⟩ <;>
      exact ⟨valid,rfl,archives,operands,saved,by first | exact objects | exact ⟨_,rfl,rfl⟩,by first | exact libraries | rfl,rfl,rfl,rfl⟩
  | ignoreObjects =>
    simp only [Model.next]
    obtain ⟨o,l⟩ := policy
    cases o <;> refine ⟨_,by simp [step,UnresolvedPolicy.set_mode,UnresolvedPolicy.set_defs,UnresolvedPolicy.set_undefs,
      UnresolvedPolicy.set_allow_shlib_undefined,UnresolvedPolicy.defs,Unresolved.ignores_shared_libs]; rfl,?_⟩ <;>
      exact ⟨valid,rfl,archives,operands,saved,by first | exact objects | exact ⟨_,rfl,rfl⟩,by first | exact libraries | rfl,rfl,rfl,rfl⟩
  | ignoreLibraries =>
    simp only [Model.next]
    obtain ⟨o,l⟩ := policy
    cases o <;> refine ⟨_,by simp [step,UnresolvedPolicy.set_mode,UnresolvedPolicy.set_defs,UnresolvedPolicy.set_undefs,
      UnresolvedPolicy.set_allow_shlib_undefined,UnresolvedPolicy.defs,Unresolved.ignores_shared_libs]; rfl,?_⟩ <;>
      exact ⟨valid,rfl,archives,operands,saved,by first | exact objects | exact ⟨_,rfl,rfl⟩,by first | exact libraries | rfl,rfl,rfl,rfl⟩
  | defs =>
    simp only [Model.next]
    obtain ⟨o,l⟩ := policy
    cases o <;> refine ⟨_,by simp [step,UnresolvedPolicy.set_mode,UnresolvedPolicy.set_defs,UnresolvedPolicy.set_undefs,
      UnresolvedPolicy.set_allow_shlib_undefined,UnresolvedPolicy.defs,Unresolved.ignores_shared_libs]; rfl,?_⟩ <;>
      exact ⟨valid,rfl,archives,operands,saved,by first | exact objects | exact ⟨_,rfl,rfl⟩,by first | exact libraries | rfl,rfl,rfl,rfl⟩
  | undefs =>
    simp only [Model.next]
    obtain ⟨o,l⟩ := policy
    cases o <;> refine ⟨_,by simp [step,UnresolvedPolicy.set_mode,UnresolvedPolicy.set_defs,UnresolvedPolicy.set_undefs,
      UnresolvedPolicy.set_allow_shlib_undefined,UnresolvedPolicy.defs,Unresolved.ignores_shared_libs]; rfl,?_⟩ <;>
      exact ⟨valid,rfl,archives,operands,saved,by first | exact objects | exact ⟨_,rfl,rfl⟩,by first | exact libraries | rfl,rfl,rfl,rfl⟩
  | allowLibrary =>
    simp only [Model.next]
    obtain ⟨o,l⟩ := policy
    cases o <;> refine ⟨_,by simp [step,UnresolvedPolicy.set_mode,UnresolvedPolicy.set_defs,UnresolvedPolicy.set_undefs,
      UnresolvedPolicy.set_allow_shlib_undefined,UnresolvedPolicy.defs,Unresolved.ignores_shared_libs]; rfl,?_⟩ <;>
      exact ⟨valid,rfl,archives,operands,saved,by first | exact objects | exact ⟨_,rfl,rfl⟩,by first | exact libraries | rfl,rfl,rfl,rfl⟩
  | disallowLibrary =>
    simp only [Model.next]
    obtain ⟨o,l⟩ := policy
    cases o <;> refine ⟨_,by simp [step,UnresolvedPolicy.set_mode,UnresolvedPolicy.set_defs,UnresolvedPolicy.set_undefs,
      UnresolvedPolicy.set_allow_shlib_undefined,UnresolvedPolicy.defs,Unresolved.ignores_shared_libs]; rfl,?_⟩ <;>
      exact ⟨valid,rfl,archives,operands,saved,by first | exact objects | exact ⟨_,rfl,rfl⟩,by first | exact libraries | rfl,rfl,rfl,rfl⟩
  | warn =>
    refine ⟨_,rfl,?_,rfl,archives,operands,saved,objects,libraries,rfl,rfl,rfl⟩
    simp_all [Model.Valid]
  | error =>
    refine ⟨_,rfl,?_,rfl,archives,operands,saved,objects,libraries,rfl,rfl,rfl⟩
    simp_all [Model.Valid]
  | keep =>
    simp only [Model.next]
    cases lld <;> refine ⟨_,by simp [step,report,unresolved_action.settle,CliNumeric.identical,
      unresolved_action.Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,DiagnosticPolicy.retain_output]; rfl,?_⟩ <;>
      refine ⟨?_,rfl,archives,operands,saved,objects,libraries,rfl,rfl,rfl⟩ <;> simp_all [Model.Valid]
  | fatal =>
    simp only [Model.next]
    cases lld <;> refine ⟨_,by simp [step,report,unresolved_action.settle,CliNumeric.identical,
      unresolved_action.Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,DiagnosticPolicy.retain_output]; rfl,?_⟩ <;>
      refine ⟨?_,rfl,archives,operands,saved,objects,libraries,rfl,rfl,rfl⟩ <;> simp_all [Model.Valid]
  | nonfatal =>
    simp only [Model.next]
    cases lld <;> refine ⟨_,by simp [step,report,unresolved_action.settle,CliNumeric.identical,
      unresolved_action.Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,DiagnosticPolicy.retain_output]; rfl,?_⟩ <;>
      refine ⟨?_,rfl,archives,operands,saved,objects,libraries,rfl,rfl,rfl⟩ <;> simp_all [Model.Valid]
  | quiet =>
    simp only [Model.next]
    cases lld <;> refine ⟨_,by simp [step,report,unresolved_action.settle,CliNumeric.identical,
      unresolved_action.Effects.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,DiagnosticPolicy.retain_output]; rfl,?_⟩ <;>
      refine ⟨?_,rfl,archives,operands,saved,objects,libraries,rfl,rfl,rfl⟩ <;> simp_all [Model.Valid]
  | push =>
    simp only [Model.next]
    obtain ⟨stack',pushed,is⟩ := Straight.result (alloc.vec.Vec.push_spec stack
      ⟨input.as_needed,input.copy_needed,input.whole_archive,input.link_static⟩ room.1)
    refine ⟨_,by simp [step,InputState.push_state,pushed]; rfl,?_⟩
    exact ⟨valid,rfl,archives,operands,by simp [is,saved,archives],objects,libraries,rfl,rfl,rfl⟩
  | pop =>
    cases most : m.saved with
    | nil =>
      have empty : stack.val = [] := by simpa [most] using saved
      simp [Model.next,most,step,InputState.pop_state,alloc.vec.Vec.pop_empty stack empty]
    | cons archives' rest =>
      simp only [Model.next,most]
      have ne : stack.val ≠ [] := by intro e; simp [e,most] at saved
      have split_ := List.dropLast_append_getLast ne
      rw [← split_] at saved
      simp only [List.map_append,List.map_cons,List.map_nil,most,List.reverse_cons] at saved
      obtain ⟨before,last⟩ := List.append_inj' saved (by simp)
      have last : (stack.val.getLast ne).link_static = archives' := by simpa using last
      refine ⟨_,by simp [step,InputState.pop_state,alloc.vec.Vec.pop,List.getLast?_eq_some_getLast ne]; rfl,?_⟩
      exact ⟨valid,rfl,last,operands,by simpa using before,objects,libraries,rfl,rfl,rfl⟩
  | library kind =>
    simp only [Model.next]
    obtain ⟨i,made,is⟩ := made_exact input kind
    obtain ⟨inputs,pushed,are⟩ := Straight.result (alloc.vec.Vec.push_spec input.inputs i room.2)
    refine ⟨_,by simp [step,InputState.push,made,pushed]; rfl,?_⟩
    exact ⟨valid,rfl,archives,by simp [are,operands,is,archives],saved,objects,libraries,rfl,rfl,rfl⟩

/-- Every option of a run in order, up to the first refusal. -/
def Model.run (lld : Bool) (m : Model) : List Token → Option Model
  | [] => some m
  | t :: ts => (m.next lld t).bind fun m => m.run lld ts

def run (lld : Bool) (w : World) : List Token → Result (Option World)
  | [] => ok (some w)
  | t :: ts => do
    let next ← step lld w t
    match next with
    | some w => run lld w ts
    | none => ok none

theorem next_grows {lld : Bool} {m m' : Model} {t : Token} (h : m.next lld t = some m') :
    m'.saved.length ≤ m.saved.length+1 ∧ m'.operands.length ≤ m.operands.length+1 := by
  have less : ∀ (x : Bool) (xs ys : List Bool), ys = x :: xs → xs.length ≤ ys.length+1 := by rintro x xs _ rfl; simp; omega
  cases t <;> cases lld <;> simp [Model.next] at h <;> (try split at h) <;> (try simp at h) <;>
    first
    | (subst h; exact ⟨less _ _ _ (by assumption),by simp⟩)
    | (subst h; simp)
    | (obtain ⟨_,_,rfl⟩ := h; simp)
    | (obtain ⟨_,rfl⟩ := h; simp)

/-- Any run of options, libraries and saved states leaves the state that the machine describes, or stops where it stops. -/
theorem run_exact {lld : Bool} (tokens : List Token) : ∀ {w : World} {m : Model}, Represents lld w m →
    m.saved.length+tokens.length ≤ Usize.max → m.operands.length+tokens.length ≤ Usize.max →
    match m.run lld tokens with
    | none => run lld w tokens = ok none
    | some m' => ∃ w', run lld w tokens = ok (some w') ∧ Represents lld w' m' := by
  induction tokens with
  | nil => intro w m h _ _; exact ⟨w,rfl,h⟩
  | cons t ts ih =>
    intro w m h few few'
    have stack : w.stack.val.length = m.saved.length := by simpa using congrArg List.length h.saved
    have inputs : w.input.inputs.val.length = m.operands.length := by simpa using congrArg List.length h.operands
    simp only [List.length_cons] at few few'
    have one := step_exact h t (by omega)
    unfold Model.run run
    cases next : m.next lld t with
    | none => rw [next] at one; simp [one]
    | some m' =>
      rw [next] at one
      obtain ⟨w',one,h'⟩ := one
      have grows := next_grows next
      simpa [one] using ih h' (by omega) (by omega)

/-- A partial link takes archives for every library, also those before `-r`. -/
theorem finish_exact (inputs : Slice bald_args_common.Input) (relocatable : Bool) :
    ∃ r, bald_args_common.finish_library_search inputs relocatable = ok r ∧
      r.val.map (·.link_static) = inputs.val.map fun i => i.link_static || relocatable := by
  unfold bald_args_common.finish_library_search
  cases relocatable with
  | false => exact ⟨_,rfl,by simp⟩
  | true =>
    simp only [ite_true,MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,core.slice.Slice.iter_mut,
      bind_ok,bind_tc_ok,uncurry_apply_pair,Bool.or_true]
    by_cases empty : inputs.val = []
    · refine ⟨inputs,?_,by simp [empty]⟩
      rw [bald_args_common.finish_library_search_loop,loop.eq_def]
      simp [bald_args_common.finish_library_search_loop.body,core.slice.iter.IteratorIterMut.next,empty]
    · let _ : Inhabited bald_args_common.Input := ⟨inputs.val.head empty⟩
      obtain ⟨r,run,len,are⟩ := Straight.result (core.slice.iter.IterMut.loop_updateBody.spec
        (fun i : bald_args_common.Input => ok { i with link_static := true }) (fun _ _ y => y.link_static = true)
        bald_args_common.finish_library_search_loop.body ⟨inputs,0⟩ rfl (by intro j _; simp)
        (by
          intro it back
          unfold bald_args_common.finish_library_search_loop.body core.slice.iter.IterMut.updateBody
          congr 1
          funext ⟨o,_,_⟩
          cases o <;> simp [uncurry]))
      refine ⟨r.slice,?_,?_⟩
      · rw [bald_args_common.finish_library_search_loop]
        erw [run]
        simp
      · apply List.ext_getElem
        · simpa using len
        · intro j small _
          have small : j < r.slice.val.length := by simpa using small
          have := are j (by rw [← len]; exact small)
          simpa [getElem!_pos,small] using this

/-- What a link does with undefined references once its options are known. -/
structure Verdict where
  kind : OutputKind
  /-- Which libraries are archives. -/
  archives : List Bool
  /-- For each library, whether a reference that it leaves undefined is reported. -/
  reports : List Bool
  /-- Whether the output is written if some reference is reported, and if none is. -/
  written : Bool × Bool

/-- Whether a reference that objects or archives leave undefined is reported, and one that shared libraries do. -/
def reported (policy : UnresolvedPolicy) (leftShared : Bool) (kind : OutputKind) : Result (Bool × Bool) := do
  let policy ← policy.resolve leftShared
  let mode ← ResolvedPolicy.mode policy
  let defs ← ResolvedPolicy.no_undefined policy
  let libraries ← ResolvedPolicy.libraries policy
  let object ← Unresolved.checks_object_undefined mode kind defs
  let library ← Unresolved.checks_shlib_undefined mode kind (libraries matches .Ignore) (libraries matches .Report)
  ok (object,library)

/-- Whether the output survives `count` reports, each a warning unless it is an error or silenced. -/
def written (lld : Bool) (policy : DiagnosticPolicy) (fatal quiet : Bool) (count : Std.U64) : Result Bool := do
  let action ← policy.action lld
  let level ← action.diagnostic lld
  let warnings := if (level matches .Warn) && !quiet then count else 0#u64
  let blocked ← bald_args_diagnostics.warnings_block_output fatal warnings (!lld && policy.keep_output)
  ok (!(level matches .Fail && count != 0#u64) && !blocked)

/-- The calls of the driver, the scanner and the last check. -/
def verdict (lld : Bool) (w : World) (count : Std.U64) : Result (Option Verdict) := do
  let resolved ← OutputMode.resolve w.mode false
  match resolved with
  | .Err _ => ok none
  | .Ok kind => do
    let relocatable ← OutputMode.relocatable w.mode
    let inputs ← bald_args_common.finish_library_search w.input.inputs.deref relocatable
    let seen ← OutputMode.saw_shared w.mode
    let shared ← OutputMode.shared w.mode
    let (object,library) ← reported w.policy (seen && !shared) kind
    let some_ ← written lld w.diagnostics w.fatal w.quiet count
    let none_ ← written lld w.diagnostics w.fatal w.quiet 0#u64
    ok (some { kind, archives := inputs.val.map (·.link_static),
               reports := inputs.val.map fun i => if i.link_static then object else library,
               written := (some_,none_) })

/-- The kind of output, unless the requests exclude each other. -/
def Model.kind (m : Model) : Option OutputKind :=
  if m.relocatable then if m.shared || m.pie then none else some .Relocatable
  else if m.shared then if m.pie then none else some .Shared
  else some (if m.pie then .Pie else .Executable)

/-- A library keeps the search mode in force where it was named. Its references are reported if the policy for its kind says
so, or else if no `-shared` came. LLD treats forced output as a warning, which `--fatal-warnings` turns into an error unless
`-w` silences it. GNU ld writes forced output regardless. -/
def Model.verdict (lld : Bool) (m : Model) : Option Verdict :=
  m.kind.map fun kind => {
    kind
    archives := m.operands.map (· || m.relocatable)
    reports := m.operands.map fun archive => !m.relocatable && (if archive then m.objects else m.libraries).getD !m.sharedSeen
    written := (if lld then (m.warn || m.keep) && (m.quiet || !m.fatal) else m.keep || m.warn && !m.fatal,true) }

def isPartial : OutputKind → Bool
  | .Relocatable => true
  | _ => false

def isShared : OutputKind → Bool
  | .Shared => true
  | _ => false

theorem kind_shape {lld : Bool} {m : Model} (valid : m.Valid lld) {k : OutputKind} (is : m.kind = some k) :
    isPartial k = m.relocatable ∧ (m.relocatable = false → (m.sharedSeen && !m.shared || isShared k) = m.sharedSeen) := by
  have seen : m.shared → m.sharedSeen := by
    cases lld <;> simp only [Model.Valid,Bool.false_eq_true,ite_true,ite_false] at valid
    · exact valid.1
    · rw [valid]; exact id
  simp only [Model.kind] at is
  cases a : m.relocatable <;> cases b : m.shared <;> cases c : m.pie <;> simp [a,b,c] at is seen <;> subst is <;>
    simp_all [isPartial,isShared]

set_option maxHeartbeats 2000000 in
theorem reported_exact {policy : UnresolvedPolicy} {objects libraries : Option Bool}
    (ho : ∃ p, UnresolvedPolicy.impl.objects policy = ok p ∧ wants p = objects) (hl : wants policy.libraries = libraries)
    (left : Bool) (kind : OutputKind) :
    reported policy left kind =
      ok (!isPartial kind && objects.getD !(left || isShared kind),!isPartial kind && libraries.getD !(left || isShared kind)) := by
  obtain ⟨p,ho,rfl⟩ := ho
  subst hl
  obtain ⟨o,l⟩ := policy
  cases o <;> simp only [UnresolvedPolicy.impl.objects,ok.injEq] at ho <;> subst ho <;> cases l <;> cases left <;> cases kind <;>
    simp [reported,wants,isPartial,isShared,UnresolvedPolicy.resolve,UnresolvedPolicy.impl.objects,UnresolvedPolicy.impl.libraries,ResolvedPolicy.mode,
      ResolvedPolicy.libraries,ResolvedPolicy.no_undefined,UnresolvedPolicy.defs,Unresolved.checks_object_undefined,
      Unresolved.checks_shlib_undefined,Unresolved.ignores_shared_libs,Unresolved.with_shlib_undefined,
      OutputKind.is_shared,OutputKind.is_relocatable,Preference.Insts.CoreCmpPartialEqPreference.eq,
      Preference.read_discriminant,Discriminant.read_discriminant,core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default,Unresolved.Insts.CoreCmpPartialEqUnresolved,Unresolved.Insts.CoreCmpPartialEqUnresolved.eq,
      Unresolved.read_discriminant]

theorem written_exact (lld warn keep fatal quiet : Bool) (count : Std.U64) :
    written lld ⟨if warn then .Warning else .Error,keep⟩ fatal quiet count =
      ok (count = 0#u64 || if lld then (warn || keep) && (quiet || !fatal) else keep || warn && (quiet || !fatal)) := by
  by_cases zero : count = 0#u64 <;> cases lld <;> cases warn <;> cases keep <;> cases fatal <;> cases quiet <;>
    simp [written,zero,DiagnosticPolicy.action,UndefAction.diagnostic,UndefAction.Insts.CoreCmpPartialEqUndefAction.eq,
      UndefAction.read_discriminant,Discriminant.read_discriminant,bald_args_diagnostics.warnings_block_output]

theorem kind_exact {lld : Bool} {m : Model} (valid : m.Valid lld) :
    ∃ r, OutputMode.resolve (kindOf lld m) false = ok r ∧ (match r with | .Ok k => some k | .Err _ => none) = m.kind := by
  obtain ⟨shared,pie,relocatable,seen,_,_,_,_,_,_,keep,quiet,_⟩ := m
  cases lld <;> cases shared <;> cases pie <;> cases relocatable <;>
    simp_all [Model.Valid,Model.kind,kindOf,OutputMode.resolve,Gnu.kind,OutputMode.check_shared_pie,OutputMode.lld,
      OutputMode.shared,OutputMode.pie,OutputMode.requests,OutputKind.resolve,core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The outcome of a link after any run of options, whatever the number of its reports. -/
theorem verdict_exact {lld : Bool} {w : World} {m : Model} (h : Represents lld w m) (count : Std.U64) (some_ : count ≠ 0#u64) :
    verdict lld w count = ok (m.verdict lld) := by
  obtain ⟨valid,mode,archives,operands,saved,objects,libraries,warn,fatal,quiet⟩ := h
  obtain ⟨r,kind,is⟩ := kind_exact valid
  obtain ⟨inputs,finish,are⟩ := finish_exact w.input.inputs.deref m.relocatable
  have shared : OutputMode.shared (kindOf lld m) = ok m.shared := by simp [OutputMode.shared,mode_requests valid]
  unfold verdict Model.verdict
  rw [mode,kind,← is]
  simp only [bind_ok,bind_tc_ok]
  cases r with
  | Err e => rfl
  | Ok k =>
    simp only [mode_relocatable valid,finish,mode_seen valid,shared,reported_exact objects libraries,warn,written_exact,fatal,quiet,
      bind_ok,bind_tc_ok,Option.map_some,uncurry_apply_pair]
    have relocatable := kind_shape valid is.symm
    have captured : inputs.val.map (·.link_static) = m.operands.map (· || m.relocatable) := by
      rw [are,← operands,List.map_map]
      simp [alloc.vec.Vec.deref,Function.comp_def]
    congr 2
    simp only [Verdict.mk.injEq,true_and]
    refine ⟨captured,?_,?_⟩
    · have split_ (a b : Bool) : (inputs.val.map fun i => if i.link_static then a else b) =
          (inputs.val.map (·.link_static)).map fun s => if s then a else b := by simp [Function.comp_def]
      rw [split_,captured,List.map_map]
      apply List.map_congr_left
      intro archive _
      simp only [Function.comp_apply]
      cases r : m.relocatable
      · rw [relocatable.1,relocatable.2 r,r]
        cases archive <;> simp
      · rw [relocatable.1,r]; simp
    · have gnu : lld = false → m.quiet = true → m.keep = true := by
        rintro rfl; simp only [Model.Valid,Bool.false_eq_true,ite_false] at valid; exact valid.2.2.2.2
      simp only [some_,decide_false,Bool.false_or,decide_true,Bool.true_or,and_true]
      cases lld
      · cases q : m.quiet
        · simp
        · simp [gnu rfl q]
      · rfl

/-- The whole command, from the defaults of either frontend. -/
theorem contract (lld : Bool) (start : InputState) (fresh : start.inputs.val = [] ∧ start.link_static = false)
    (settings : link_mode.Settings) (tokens : List Token) (few : tokens.length ≤ Usize.max) (count : Std.U64)
    (some_ : count ≠ 0#u64) :
    (do let mode ← OutputMode.new lld
        let after ← run lld ⟨mode,settings,⟨.Inherit,.Inherit⟩,⟨.Error,false⟩,false,false,start,.new _⟩ tokens
        match after with
        | none => ok none
        | some w => verdict lld w count) = ok ((({} : Model).run lld tokens).bind (·.verdict lld)) := by
  have new : OutputMode.new lld = ok (kindOf lld {}) := by
    cases lld <;> simp [OutputMode.new,kindOf,Requests.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default]
  have h : Represents lld ⟨kindOf lld {},settings,⟨.Inherit,.Inherit⟩,⟨.Error,false⟩,false,false,start,.new _⟩ {} :=
    ⟨by cases lld <;> simp [Model.Valid],rfl,fresh.2,by simp [fresh.1],by simp,⟨_,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  have done := run_exact tokens h (by simpa using few) (by simpa using few)
  rw [new]
  simp only [bind_ok,bind_tc_ok]
  cases e : ({} : Model).run lld tokens with
  | none => rw [e] at done; simp [done]
  | some m =>
    rw [e] at done
    obtain ⟨w,done,h⟩ := done
    simp [done,verdict_exact h count some_]

/-- `--push-state -Bstatic -l:a --pop-state -l:b -z defs --noinhibit-exec` -/
theorem contract_example (start : InputState) (settings : link_mode.Settings) (kind : bald_args_common.InputKind) :
    (do let mode ← OutputMode.new false
        let after ← run false ⟨mode,settings,⟨.Inherit,.Inherit⟩,⟨.Error,false⟩,false,false,{start with inputs := .new _, link_static := false},.new _⟩
          [.push,.archive,.library kind,.pop,.library kind,.defs,.keep]
        match after with
        | none => ok none
        | some w => verdict false w 1#u64) =
      ok (some { kind := .Executable, archives := [true,false], reports := [true,true], written := (true,true) }) :=
  (contract false {start with inputs := .new _, link_static := false} ⟨rfl,rfl⟩ settings _ (by simp; scalar_tac) 1#u64 (by simp)).trans rfl

#print axioms contract
#print axioms contract_example
end bald_args_parse_a
