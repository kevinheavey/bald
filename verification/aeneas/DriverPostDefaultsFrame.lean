import CommandSteps

/-! Extend CommandSteps' normal-step argument to the three observations
missing from View. Rest is arbitrary, including the callbacks for file
names and warnings. Use the existing equality proofs for all steps
which preserve the entire ParseState. -/
namespace DriverPostDefaults
open Aeneas Aeneas.Std Result bald_args bald_args_finish CommandSteps

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {σ : Type} [Foreign σ] {R : Type} {I : Rest (σ := σ) R}
  {s t : bald_args_state.ParseState (σ := σ)} {r r' : R}

def extra (x : bald_args_state.ParseState (σ := σ)) :=
  (x.common.icf, x.diagnostics.args.why_live, x.diagnostics.args.print_symbol_counts)

private theorem name_image_extra (run : name_image s = ok t) : extra t = extra s := by
  unfold name_image at run
  split at run
  · ends run; rfl
  · cases h : s.script.output_from_script <;> simp [h,core.option.Option.take] at run <;> cases run <;> rfl

private theorem define_extra (v : Simple (view s)) {o} (run : define I s false r = ok (o,t,r')) : extra t = extra s := by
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

private theorem arrange_extra (h : (view s).sections = none) {o} (run : arrange I s false r = ok (o,t,r')) : extra t = extra s := by
  replace h : s.script.script_sections = none := h
  simp only [arrange,h,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  ends run
  rfl

private theorem target_extra (run : bald_args_finish.target s = ok t) : extra t = extra s := by
  unfold bald_args_finish.target at run
  split at run
  · ends run; rfl
  · obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    ends run
    rfl

private theorem format_extra (v : Simple (view s)) (none_ : (view s).targets = []) {o} (run : format I s false r = ok (o,t,r')) :
    extra t = extra s := by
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
  have eq := target_extra run'
  exact eq

private theorem static_inputs_extra {p} (run : static_inputs I s p r = ok (t,r')) : extra t = extra s := by
  unfold static_inputs at run
  split at run
  · obtain ⟨⟨_,_⟩,_,run⟩ := bound run
    ends run; rfl
  · ends run; rfl

private theorem safe_thunks_extra {o} (run : safe_thunks I s r = ok (o,t,r')) : extra t = extra s := by
  unfold safe_thunks at run
  cases h : s.common.icf <;> rw [h] at run <;> obtain ⟨_,e,run⟩ := bound run <;> obtain rfl := of_ok e <;>
    simp only at run
  · ends run; simp only [extra,h]
  · obtain ⟨⟨_,_,_⟩,_,run⟩ := bound run
    ends run; simp only [extra,h]

private theorem versions_extra {l o} (run : versions I s l r = ok (o,t,r')) : extra t = extra s := by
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

private theorem name_outputs_extra {d} (run : name_outputs I s r = ok (d,t,r')) : extra t = extra s := by
  unfold name_outputs at run
  iterate 3 obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  simp only [core.option.Option.take] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨⟨⟨_,_⟩,_⟩,_,run⟩ := bound run
  ends run
  rfl

theorem patchable_extra (run : patchable I s r = ok (t,r')) : extra t = extra s := by
  unfold patchable at run
  replace run := bound run; obtain ⟨⟨q,_⟩,_,run⟩ := run
  cases q <;> dsimp only at run <;> ends run <;> rfl

theorem name_map_extra (run : name_map I s r = ok (t,r')) : extra t = extra s := by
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

theorem settle_extra (v : Simple (view s)) (none_ : (view s).targets = []) {id d} (run : settle I s r = ok (.Ok (id,d),t,r')) :
    extra t = extra s := by
  unfold settle at run
  rw [show bald_args_output_mode.OutputMode.lld s.common.mode = ok false from modes v.gnu] at run
  obtain ⟨_,e,run⟩ := bound run
  obtain rfl := of_ok e
  obtain ⟨partly,_,run⟩ := bound run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  obtain ⟨⟨q,_⟩,_,run⟩ := bound run
  went run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨q,_,run⟩ := bound run
  rcases q with q | q <;> dsimp only at run
  case Err =>
    obtain ⟨⟨_,_⟩,_,run⟩ := bound run
    ends run
  obtain ⟨⟨t1,_⟩,h1,run⟩ := bound run
  have e1 := start_same (by exact v.startup) h1
  have x1 : extra t1 = extra s := by rw [e1]; rfl
  have h1 : view t1 = view s := by rw [e1]; rfl
  obtain ⟨t2,h2,run⟩ := bound run
  have x2 : extra t2 = extra s := (name_image_extra h2).trans x1
  have h2 : view t2 = view s := (name_image_view h2).trans h1
  obtain ⟨t3,h3,run⟩ := bound run
  have x3 : extra t3 = extra s := (congrArg extra (power_same (by rw [h2]; exact v.power) h3)).trans x2
  have h3 : view t3 = view s := (congrArg view (power_same (by rw [h2]; exact v.power) h3)).trans h2
  obtain ⟨⟨t4,_⟩,h4,run⟩ := bound run
  have x4 : extra t4 = extra s := (congrArg extra (metal_same (by rw [h3]; exact v.metal) h4)).trans x3
  have h4 : view t4 = view s := (congrArg view (metal_same (by rw [h3]; exact v.metal) h4)).trans h3
  obtain ⟨⟨_,t5,_⟩,h5,run⟩ := bound run
  have x5 : extra t5 = extra s := (define_extra (by rw [h4]; exact v) h5).trans x4
  have h5 : view t5 = view s := (define_view (by rw [h4]; exact v) h5).trans h4
  went run
  obtain ⟨⟨_,_,_,_,_⟩,_,run⟩ := bound run
  went run
  obtain ⟨⟨_,t6,_⟩,h6,run⟩ := bound run
  have e6 := arrange_view (by exact (congrArg View.sections h5).trans v.sections) h6
  have x6 : extra t6 = extra s := (arrange_extra (by exact (congrArg View.sections h5).trans v.sections) h6).trans x5
  have h6 : view t6 = view s := e6.trans h5
  went run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  went run
  obtain ⟨⟨_,t7,_⟩,h7,run⟩ := bound run
  have x7 : extra t7 = extra s := (format_extra (by rw [h6]; exact v) (by rw [h6]; exact none_) h7).trans x6
  have h7 : (view t7).past = (view s).past := (format_view (by rw [h6]; exact v) (by rw [h6]; exact none_) h7).trans (congrArg _ h6)
  went run
  obtain ⟨⟨t8,_⟩,h8,run⟩ := bound run
  have x8 : extra t8 = extra s := (static_inputs_extra h8).trans x7
  have h8 : (view t8).past = (view s).past := (congrArg _ (static_inputs_view h8)).trans h7
  obtain ⟨⟨t9,_⟩,h9,run⟩ := bound run
  have x9 : extra t9 = extra s := (congrArg extra (frame_header_same (.of_past h8 v) h9)).trans x8
  have h9 : (view t9).past = (view s).past := (congrArg (fun x => (view x).past) (frame_header_same (.of_past h8 v) h9)).trans h8
  obtain ⟨⟨_,t10,_⟩,h10,run⟩ := bound run
  have x10 : extra t10 = extra s := (safe_thunks_extra h10).trans x9
  have h10 : (view t10).past = (view s).past := (congrArg _ (safe_thunks_view h10)).trans h9
  went run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  went run
  obtain ⟨⟨t11,_⟩,h11,run⟩ := bound run
  have x11 : extra t11 = extra s := (congrArg extra (script_entry_same (.of_past h10 v) h11)).trans x10
  obtain ⟨⟨_,t12,_⟩,h12,run⟩ := bound run
  have x12 : extra t12 = extra s := (versions_extra h12).trans x11
  went run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  went run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  obtain ⟨⟨_,t13,_⟩,h13,run⟩ := bound run
  ends run
  exact (name_outputs_extra h13).trans x12

#print axioms settle_extra
end DriverPostDefaults
