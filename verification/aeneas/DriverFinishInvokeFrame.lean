import CommandEnd

/-! The finish projection in CommandSteps covers the options consumed by
the link. Here we follow the Mach-O and ignored-argument payloads too.
Only the SafeThunks request can hand the former to a mutable callback. -/
namespace LinkReference.Equivalence.DriverFinishInvoke
open Aeneas Aeneas.Std Result bald_args bald_args_finish CommandSteps

variable {σ R : Type} [Foreign σ] {I : Rest (σ := σ) R}
  {s t : bald_args_state.ParseState (σ := σ)} {r r' : R}

private def fields (s : bald_args_state.ParseState (σ := σ)) :=
  (s.common.icf,s.macho,s.relink_ignored_args)

private theorem image (run : name_image s = ok t) :
    fields t = fields s := by
  unfold name_image at run
  split at run
  · ends run; rfl
  cases h : s.script.output_from_script <;> simp [h,core.option.Option.take] at run <;> cases run <;> rfl

private theorem definitions (v : Simple (view s)) {o} (run : define I s false r = ok (o,t,r')) :
    fields t = fields s := by
  have sections : s.script.script_sections = none := v.sections
  have exprs : s.elf_dynamic.defsym_exprs.val = [] := v.exprs
  have aliases : s.elf_dynamic.args.defsym_aliases.val = [] := v.aliases
  have ordered : s.elf_dynamic.defsym_order.val = [] := v.ordered
  have guard : scripted s false = ok false := by simp [scripted,sections,exprs,aliases,ordered,empty_run]
  simp only [define,guard,bind_ok,Bool.false_eq_true,ite_false] at run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  ends run; rfl

private theorem position (h : s.script.script_sections = none) {o}
    (run : arrange I s false r = ok (o,t,r')) : fields t = fields s := by
  simp only [arrange,h,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false] at run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  ends run; rfl

private theorem targets (run : bald_args_finish.target s = ok t) : fields t = fields s := by
  unfold bald_args_finish.target at run
  split at run
  · ends run; rfl
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  ends run; rfl

private theorem formatFields (v : Simple (view s)) (empty : (view s).targets = []) {o}
    (run : format I s false r = ok (o,t,r')) : fields t = fields s := by
  have sections : s.script.script_sections = none := v.sections
  have replaces : s.script.search_dirs.2 = false := v.replaces
  have names : s.script.script_targets.val = [] := empty
  have events : s.script.format_events.val = [] := v.events
  have fmt : s.optimization.args.oformat = none := v.format
  have guard : formatted s = ok false := by
    unfold formatted
    generalize s.script.search_dirs = d at replaces
    obtain ⟨_,_⟩ := d
    cases replaces
    simp [sections,names,events,empty_run]
  simp only [format,guard,bind_ok,Bool.false_eq_true,ite_false] at run
  replace run := bound run; obtain ⟨f,eq,run⟩ := run
  obtain rfl : f = none := by rw [fmt] at eq; split at eq <;> exact (of_ok eq).symm
  simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false] at run
  replace run := bound run; obtain ⟨_,h,run⟩ := run
  ends run
  rw [targets h]; rfl

private theorem inputs {p} (run : static_inputs I s p r = ok (t,r')) : fields t = fields s := by
  unfold static_inputs at run
  split at run
  · obtain ⟨⟨_,_⟩,_,run⟩ := bound run
    ends run; rfl
  ends run; rfl

private theorem versionFields {o} (run : versions I s false r = ok (o,t,r')) : fields t = fields s := by
  unfold versions at run
  replace run := bound run; obtain ⟨b,_,run⟩ := run
  split at run
  · split at run
    · obtain ⟨⟨_,_⟩,_,run⟩ := bound run
      ends run; rfl
    ends run; rfl
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨q,_⟩,_,run⟩ := run
  replace run := bound run; obtain ⟨_,e,run⟩ := run
  cases q <;> obtain rfl := of_ok e <;> dsimp only at run
  · split at run
    · simp only [core.option.Option.take] at run
      obtain ⟨⟨_,_⟩,_,run⟩ := bound run
      ends run; rfl
    ends run; rfl
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  ends run; rfl

private theorem outputs {d} (run : name_outputs I s r = ok (d,t,r')) : fields t = fields s := by
  unfold name_outputs at run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  simp only [core.option.Option.take] at run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨⟨_,_⟩,_⟩,_,run⟩ := run
  ends run; rfl

private theorem patch (run : patchable I s r = ok (t,r')) : fields t = fields s := by
  unfold patchable at run
  replace run := bound run; obtain ⟨⟨q,_⟩,_,run⟩ := run
  cases q <;> dsimp only at run <;> ends run <;> rfl

private theorem mapFile (run : name_map I s r = ok (t,r')) : fields t = fields s := by
  unfold name_map at run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  split at run
  · ends run; rfl
  split at run
  · ends run; rfl
  cases h : s.common.args.map_file <;> simp only [core.option.Option.take,h] at run
  · ends run; rfl
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  ends run; rfl

private abbrev Fields :=
  bald_args_state.IcfRequest × bald_args_macho.MachoArgs × bald_args_common.IgnoredArgs

private def Source (I : Rest (σ := σ) R) (before : Fields)
    (m : bald_args_macho.MachoArgs) (a : bald_args_common.IgnoredArgs) : Prop :=
  (m = before.2.1 ∨ before.1 = .SafeThunks ∧ ∃ u v, I.safe_thunks u before.2.1 = ok (.Ok (),v,m)) ∧
  a = before.2.2

private theorem safe (run : safe_thunks I s r = ok (.Ok (),t,r')) :
    Source I (fields s) t.macho t.relink_ignored_args := by
  unfold safe_thunks at run
  cases h : s.common.icf <;> rw [h] at run <;> obtain ⟨_,e,run⟩ := bound run <;> obtain rfl := of_ok e <;> simp at run
  · obtain ⟨rfl,rfl⟩ := run
    exact ⟨.inl rfl,rfl⟩
  replace run := bound run; obtain ⟨⟨q,_,_⟩,call,run⟩ := run
  ends run
  exact ⟨.inr ⟨h,_,_,call⟩,rfl⟩

private theorem settleSource (v : Simple (view s)) (empty : (view s).targets = []) {id d}
    (run : settle I s r = ok (.Ok (id,d),t,r')) :
    Source I (fields s) t.macho t.relink_ignored_args := by
  unfold settle at run
  rw [show bald_args_output_mode.OutputMode.lld s.common.mode = ok false from modes v.gnu] at run
  replace run := bound run; obtain ⟨_,e,run⟩ := run
  obtain rfl := of_ok e
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  went run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨q,_,run⟩ := run
  cases q <;> dsimp only at run
  case Err =>
    obtain ⟨⟨_,_⟩,_,run⟩ := bound run
    ends run
  replace run := bound run; obtain ⟨⟨t1,_⟩,h1,run⟩ := run
  obtain rfl := start_same (by exact v.startup) h1
  replace run := bound run; obtain ⟨t2,h2,run⟩ := run
  have v2 : view t2 = view s := (name_image_view h2).trans rfl
  have f2 : fields t2 = fields s := (image h2).trans rfl
  replace run := bound run; obtain ⟨t3,h3,run⟩ := run
  have e3 := power_same (by rw [v2]; exact v.power) h3
  replace run := bound run; obtain ⟨⟨t4,_⟩,h4,run⟩ := run
  have e4 := (metal_same (by rw [e3,v2]; exact v.metal) h4).trans e3
  replace run := bound run; obtain ⟨⟨_,t5,_⟩,h5,run⟩ := run
  have v5 := (define_view (by rw [e4,v2]; exact v) h5).trans ((congrArg view e4).trans v2)
  have f5 := (definitions (by rw [e4,v2]; exact v) h5).trans ((congrArg fields e4).trans f2)
  went run
  replace run := bound run; obtain ⟨⟨_,_,_,_,_⟩,_,run⟩ := run
  went run
  replace run := bound run; obtain ⟨⟨_,t6,_⟩,h6,run⟩ := run
  have sec : t5.script.script_sections = none := (congrArg View.sections v5).trans v.sections
  have v6 : view t6 = view s := (arrange_view (by exact sec) h6).trans v5
  have f6 : fields t6 = fields s := (position (by exact sec) h6).trans f5
  went run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  went run
  replace run := bound run; obtain ⟨⟨_,t7,_⟩,h7,run⟩ := run
  have v7 := (format_view (by rw [v6]; exact v) (by rw [v6]; exact empty) h7).trans (congrArg _ v6)
  have f7 := (formatFields (by rw [v6]; exact v) (by rw [v6]; exact empty) h7).trans f6
  went run
  replace run := bound run; obtain ⟨⟨t8,_⟩,h8,run⟩ := run
  have v8 := (congrArg View.past (static_inputs_view h8)).trans v7
  have f8 := (inputs h8).trans f7
  replace run := bound run; obtain ⟨⟨t9,_⟩,h9,run⟩ := run
  have e9 := frame_header_same (.of_past v8 v) h9
  replace run := bound run; obtain ⟨⟨_,t10,_⟩,h10,run⟩ := run
  have v10 := (congrArg View.past (safe_thunks_view h10)).trans (by rw [e9]; exact v8 : (view t9).past = (view s).past)
  obtain ⟨⟨⟩,success,run2⟩ := tried run (by
    intro e; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  replace run := run2
  clear run2
  dsimp only at run
  rw [success] at h10
  have src := safe h10
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  went run
  replace run := bound run; obtain ⟨⟨t11,_⟩,h11,run⟩ := run
  have e11 := script_entry_same (.of_past v10 v) h11
  replace run := bound run; obtain ⟨⟨_,t12,_⟩,h12,run⟩ := run
  have f12 := (versionFields h12).trans (congrArg fields e11)
  went run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  went run
  replace run := bound run; obtain ⟨⟨_,_⟩,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨_,t13,_⟩,h13,run⟩ := run
  have f13 : fields t13 = fields t10 := (outputs h13).trans f12
  ends run
  rw [e9,f8] at src
  rwa [show t.macho = t10.macho from congrArg (·.2.1) f13,
    show t.relink_ignored_args = t10.relink_ignored_args from congrArg (·.2.2) f13]

variable {g : Grammar} {out : Finished (σ := σ)} {b : CommandOptions.Bald σ}

private theorem buildFields {k id d} (run : bald_args_finish.build I s g r k id d = ok (.Ok out,r')) :
    out.macho = s.macho ∧ out.relink_ignored_args = s.relink_ignored_args := by
  unfold bald_args_finish.build at run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  went run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨_,_,_⟩,_,run⟩ := run
  went run
  ends run
  exact ⟨rfl,rfl⟩

/-- Even a SafeThunks callback leaves the ignored arguments unchanged.
A changed Mach-O record must come from an actual successful callback. -/
theorem frameCases (ready : CommandEnd.Ready s b) (gnu : g.gnu = true) (elf : g.elf = true)
    (run : finish I s g r = ok (.Ok out,r')) :
    (out.macho = s.macho ∨ s.common.icf = .SafeThunks ∧
      ∃ u v, I.safe_thunks u s.macho = ok (.Ok (),v,out.macho)) ∧
    out.relink_ignored_args = s.relink_ignored_args := by
  unfold finish at run
  replace run := bound run; obtain ⟨⟨_,t1,_⟩,beg,run⟩ := run
  have init := begin_same ready.simple gnu beg
  subst t1
  went run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨⟨_,_⟩,inc,run⟩ := run
  have eq := (patchable_view inc).1
  replace run := bound run; obtain ⟨⟨_,t2,_⟩,settled,run⟩ := run
  obtain ⟨⟨_,_⟩,rfl,run'⟩ := tried run (by
    intro e; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  replace run := run'
  clear run'
  dsimp only at run
  have start : ∀ t : bald_args_state.ParseState (σ := σ), view t = view s →
      Simple (view t) ∧ (view t).targets = [] := fun _ h => by rw [h]; exact ⟨ready.simple,ready.targets⟩
  obtain ⟨simple,empty⟩ := start _ eq
  have src := settleSource simple empty settled
  have same := (settle_view simple empty settled).1
  replace run := bound run; obtain ⟨⟨t3,_⟩,mapped,run⟩ := run
  replace run := bound run; obtain ⟨⟨t4,_⟩,entered,run⟩ := run
  have past := (congrArg View.past (name_map_view mapped)).trans same
  obtain ⟨_,_,_,_,entry⟩ := enter_run (Simple.of_past past simple).gnu elf entered
  replace run := bound run; obtain ⟨_,_,run⟩ := run
  replace run := bound run; obtain ⟨kind,_,run⟩ := run
  cases kind <;> dsimp only at run
  case Err =>
    obtain ⟨⟨_,_⟩,_,run⟩ := bound run
    ends run
  replace run := bound run; obtain ⟨⟨_,_,_⟩,_,run⟩ := run
  went run
  have made := buildFields run
  have before := patch inc
  have after := mapFile mapped
  rw [before] at src
  rw [made.1,made.2,entry]
  change Source I (fields s) t3.macho t3.relink_ignored_args
  rwa [show t3.macho = t2.macho from congrArg (·.2.1) after,
    show t3.relink_ignored_args = t2.relink_ignored_args from congrArg (·.2.2) after]

theorem frame (ready : CommandEnd.Ready s b) (ordinary : s.common.icf ≠ .SafeThunks)
    (gnu : g.gnu = true) (elf : g.elf = true) (run : finish I s g r = ok (.Ok out,r')) :
    out.macho = s.macho ∧ out.relink_ignored_args = s.relink_ignored_args := by
  obtain ⟨m,a⟩ := frameCases ready gnu elf run
  exact ⟨m.resolve_right (fun h => ordinary h.1),a⟩

#print axioms frameCases
#print axioms frame
end LinkReference.Equivalence.DriverFinishInvoke
