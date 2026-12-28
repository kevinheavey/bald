import CommandSteps

/-! Exact arguments of the remaining Rest calls in the direct GNU
settlement. The witnesses are the returned data and mutable Rest at each
borrow. No success requirement is placed on callbacks outside this path. -/
namespace LinkReference.Equivalence.DriverFinishInvoke
set_option maxHeartbeats 1200000
open Aeneas Aeneas.Std Result bald_args bald_args_finish CommandSteps
variable {σ R : Type} [Foreign σ]

namespace Settle

abbrev State (σ : Type) [Foreign σ] := bald_args_state.ParseState (σ := σ)

def words (s : State σ) : State σ :=
  { s with
    elf_link.reports.traced := alloc.vec.Vec.new _
    diagnostics.args.print_map := s.common.print_map
    diagnostics.args.trace_symbols := s.elf_link.reports.traced }

def ignored (sel : bald_args_build_id.Selection) : Bool := sel matches .IgnoredStyle

def pages (s : State σ) (order : Option bald_input_script.CliScriptOrder)
    (z warnings : alloc.vec.Vec String) (tag : bald_args_elf_formats.Memtag)
    (position : bald_args_common.NamedFilePosition) : State σ :=
  { words s with
    elf_layout.build_id := .Disabled
    elf_dynamic.cli_script_order := order
    elf_dynamic.defsyms_before_script := none
    script.defsyms_only := false
    elf_link.ignored_z := z
    script.warnings := warnings
    optimization.args.memtag := tag
    script.literal_input_mode := some position }

def bundle (s : State σ) : State σ :=
  match s.common.information.output_format with
  | none => s
  | some f => { s with script.script_targets := .from [f] (by scalar_tac) }

def versioned (s : State σ) (v : bald_version_script.VersionScript (σ := σ)) : State σ :=
  { s with elf_dynamic.args.version_script := some v }

/-- A default version, if requested, gets the script returned by the
version-text callback or the original script on the empty-text branch. -/
def Defaults (I : Rest (σ := σ) R) (s : State σ) (r : R) (t : State σ) (r' : R) : Prop :=
  if s.elf_link.default_symver then
    ∃ v, I.default_version r s.elf_dynamic.args.version_script s.common.args false = ok (v,r') ∧
      t = versioned s v
  else t = s ∧ r' = r

def Versions (I : Rest (σ := σ) R) (s : State σ) (r : R) (t : State σ) (r' : R) : Prop :=
  if s.elf_dynamic.version_text.val.isEmpty then Defaults I s r t r'
  else ∃ v next, I.version_script r s.elf_dynamic.version_text false = ok (.Ok v,next) ∧
    Defaults I (versioned {s with elf_dynamic.version_text := alloc.vec.Vec.new _} v) next t r'

def names (s : State σ) : Outputs :=
  ⟨s.common.args.output,s.common.args.map_file,s.common.args.dependency_file,
    s.common.args.reproduce,s.elf_link.args.gc_report⟩

end Settle

open Settle

/-- Only actual callback calls. In particular the page, bundle and input
checks see the positions, target and script installed by the preceding
steps. A caller may constrain the last path list, output names and Rest. -/
def SettleEffects (I : Rest (σ := σ) R) (s : State σ) (r : R) (d : Derived) (o : Outputs)
    (inputs : bald_args_state.InputState) (r' : R) : Prop :=
  ∃ r₁ r₂ order r₃ z warnings tag pos r₄,
    I.check_words r (words s) = ok (.Ok (),r₁) ∧
    I.definitions r₁ s.elf_dynamic.cli_script_order (alloc.vec.Vec.deref s.elf_dynamic.args.defsyms) =
      ok (r₂,order) ∧
    I.warnings r₂ (ignored s.elf_layout.build_id) s.common s.elf_link.ignored_z
      s.script.warnings s.optimization.args.memtag = ok (.Ok (),r₃,z,warnings,tag) ∧
    I.position r₃ s.input = ok (pos,r₄) ∧
    let p := pages s order z warnings tag pos
    ∃ r₅ r₆ u r₇ r₈ r₉,
      I.check_pages r₄ p = ok (.Ok (),r₅) ∧
      I.check_bundle r₅ (bundle p) = ok (.Ok (),r₆) ∧
      Versions I (bundle p) r₆ u r₇ ∧
      I.check_inputs r₇ u = ok (.Ok (),r₈) ∧
      I.input_paths r₈ u.input u.elf_link u.macho false = ok (inputs,r₉) ∧
      I.outputs r₉ (names u) u.common.args.chroot u.common.repro u.common.time_trace
        u.diagnostics.separate_debug_file = ok ((o,d),r')

def SettleCalls (I : Rest (σ := σ) R) (s : State σ) (r : R) : Prop :=
  ∃ d o inputs r', SettleEffects I s r d o inputs r'

namespace Settle
variable {s t : State σ} {I : Rest (σ := σ) R} {r r' : R}

theorem versions_ok (h : Versions I s r t r') :
    versions I s false r = ok (.Ok (),t,r') := by
  unfold Versions Defaults at h
  unfold versions
  rw [empty_run]
  split at h
  · rename_i empty
    split at h
    · rename_i ys
      obtain ⟨v,run,rfl⟩ := h
      simp [empty,ys,core.option.Option.take,run,versioned]
    · rename_i no
      obtain ⟨rfl,rfl⟩ := h
      simp [empty,no]
  · rename_i nonempty
    obtain ⟨v,next,script,h⟩ := h
    by_cases ys : s.elf_link.default_symver = true
    · simp [versioned,ys] at h
      obtain ⟨w,run,rfl⟩ := h
      simp [nonempty,ys,core.mem.take,alloc.vec.Vec.Insts.CoreDefaultDefault.default,
        script,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.take,run]
    · simp [versioned,ys] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [nonempty,ys,core.mem.take,alloc.vec.Vec.Insts.CoreDefaultDefault.default,
        script,core.result.Result.Insts.CoreOpsTry.branch]

theorem frame_ok (v : Simple (view s)) (ordinary : s.common.icf ≠ .SafeThunks) (r : R)
    (I : Rest (σ := σ) R) :
    frame_header I s r = ok (s,r) ∧ safe_thunks I s r = ok (.Ok (),s,r) ∧
    script_entry I s r = ok (s,r) := by
  have sections : s.script.script_sections = none := v.sections
  have fmt : s.optimization.args.oformat = none := v.format
  have called : s.script.script_entry = none := v.called
  refine ⟨by simp [frame_header,fmt,replaced_run sections],?_,by simp [script_entry,sections,called]⟩
  unfold safe_thunks
  cases h : s.common.icf with
  | SafeThunks => contradiction
  | Mode m => simp [← h]

theorem target_ok (s : State σ) : bald_args_finish.target s = ok (bundle s) := by
  unfold bald_args_finish.target bundle
  cases h : s.common.information.output_format with
  | none => rfl
  | some f =>
    have push : alloc.vec.Vec.push (.from [] (by scalar_tac)) f = ok (.from [f] (by scalar_tac)) := by
      unfold alloc.vec.Vec.push
      dsimp only
      split
      · rfl
      · rename_i no
        simp at no
        scalar_tac
    simp [alloc.string.String.Insts.CoreCloneClone.clone,alloc.vec.Vec.clear,push]

theorem format_ok (v : Simple (view s)) (targets : s.script.script_targets.val = [])
    (I : Rest (σ := σ) R) (r : R) :
    format I s false r = ok (.Ok (),bundle s,r) := by
  have sections : s.script.script_sections = none := v.sections
  have replaces : s.script.search_dirs.2 = false := v.replaces
  have events : s.script.format_events.val = [] := v.events
  have fmt : s.optimization.args.oformat = none := v.format
  have own : formatted s = ok false := by
    unfold formatted
    generalize s.script.search_dirs = d at replaces
    obtain ⟨_,_⟩ := d
    cases replaces
    simp [sections,targets,events,empty_run]
  have same : {s with optimization.args.oformat := none} = s := by rw [← fmt]
  simp [format,own,fmt,same,target_ok]

end Settle
end LinkReference.Equivalence.DriverFinishInvoke
