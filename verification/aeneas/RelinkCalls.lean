import RelinkJoin

/-! From the proof of the inputs to the changes that a patch is made of. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_fast_relink_cache
open bald_fast_relink_plan (ForeignVerdict ChangedInput CacheUpdatePlan)
variable {σ : Type} [Foreign σ] [Calls σ]
namespace RelinkCalls

/-- What a verdict asks for: the inputs with new bytes that the proof returned, or nothing. -/
inductive Handed (plan : CacheUpdatePlan) (files : alloc.vec.Vec ChangedInput) : ForeignVerdict → Prop where
  | same (none : files.val = []) : Handed plan files (.Null plan)
  | changed : Handed plan files (.Changed ⟨plan,files,none⟩)

omit [Calls σ] in
theorem handed {plan files v} (run : retry.verdict plan files = ok v) : Handed plan files v := by
  unfold retry.verdict at run
  peel run with empty asked
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  · subst yes
    cases ParseRun.same run
    exact .same (by simpa [alloc.vec.Vec.is_empty] using asked)
  · peel run with update turned
    cases ParseRun.same turned
    peel run with changes made
    cases ParseRun.same made
    cases ParseRun.same run
    exact .changed

/-- A cache whose inputs were decoded for the command of today. -/
structure Read (cache : bald_input_cache_state.CacheRead) (direct : Dyn (fun d => core.ops.function.Fn d Unit (alloc.vec.Vec Str)))
    (loaded : bald_input_cache_format.Loaded) (command : manifest.CommandMatch) (inputs : bald_fast_relink_plan.input.InputManifest) : Prop where
  opened : bald_input_cache_state.CacheRead.loaded cache = ok (some loaded)
  matched : ∃ now recorded strict rename, bald_input_cache_state.args_identity cache = ok (some now) ∧
    bald_input_cache_format.Loaded.recorded_command loaded = ok recorded ∧
    bald_cache_metadata_types.ArgumentIdentity.args_hash now = ok strict ∧
    bald_cache_metadata_types.ArgumentIdentity.rename_args_hash now = ok rename ∧
    manifest.CommandMatch.check recorded strict rename = ok (.Ok command)
  inputs : ∃ root, bald_input_cache_state.CacheRead.chroot cache = ok root ∧ manifest.decode loaded root command direct = ok (some inputs)

private theorem proves {P : Type} {par cache direct reads slot} {build : bald_fast_relink_inspect.Build P} {r slot1}
    (run : prove par cache direct reads slot build = ok (r,slot1)) :
    (slot1 = slot ∧ ∃ miss, r = .Err miss) ∨ ∃ loaded command inputs, Read cache direct loaded command inputs ∧
      ∃ s, prove_inputs par cache loaded inputs reads (core.option.Option.is_some slot) build = ok s ∧
        ((∃ proved, s = .Ok proved ∧ r = .Ok proved ∧ slot1 = slot) ∨ ∃ refused, s = .Err refused ∧ r = .Err refused.miss ∧
          (slot1 = slot ∨ ∃ read, refused.read = some read ∧ slot1 = some (some read))) := by
  unfold prove at run
  peel run with o loaded_
  cases o with
  | none =>
    dsimp only at run
    peel run with b asked
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run <;> cases ParseRun.same run <;> exact .inl ⟨rfl,_,rfl⟩
  | some loaded =>
  dsimp only at run
  peel run with o1 now_
  peel run with r1 supplied
  peel run with flow going
  obtain ⟨now,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
  case' inr =>
    peel run with r2 left
    cases ParseRun.same run
    obtain ⟨_,_,left⟩ := ParseRun.bind_ok.mp left
    cases ParseRun.same left
    exact .inl ⟨rfl,_,rfl⟩
  cases ParseRun.supplied supplied
  dsimp only at run
  peel run with recorded recorded_
  peel run with strict strict_
  peel run with rename rename_
  peel run with r2 checked
  peel run with flow going
  obtain ⟨command,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
  case' inr =>
    peel run with r2 left
    cases ParseRun.same run
    obtain ⟨_,_,left⟩ := ParseRun.bind_ok.mp left
    cases ParseRun.same left
    exact .inl ⟨rfl,_,rfl⟩
  dsimp only at run
  peel run with region entered
  peel run with empty asked
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · cases ParseRun.same run
    exact .inl ⟨rfl,_,rfl⟩
  peel run with root rooted
  peel run with o3 decoded
  peel run with r3 supplied
  peel run with flow going
  obtain ⟨inputs,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
  case' inr =>
    peel run with r2 left
    cases ParseRun.same run
    obtain ⟨_,_,left⟩ := ParseRun.bind_ok.mp left
    cases ParseRun.same left
    exact .inl ⟨rfl,_,rfl⟩
  cases ParseRun.supplied supplied
  dsimp only at run
  peel run with s proving
  refine .inr ⟨loaded,command,inputs,⟨loaded_,⟨now,recorded,strict,rename,now_,recorded_,strict_,rename_,checked⟩,root,rooted,decoded⟩,
    s,proving,?_⟩
  cases s with
  | Ok proved =>
    cases ParseRun.same run
    exact .inl ⟨proved,rfl,rfl,rfl⟩
  | Err refused =>
    refine .inr ⟨refused,rfl,?_⟩
    cases slot with
    | none =>
      cases ParseRun.same run
      exact ⟨rfl,.inl rfl⟩
    | some slot =>
      dsimp only at run
      cases read : refused.read with
      | none =>
        rw [read] at run
        cases ParseRun.same run
        exact ⟨rfl,.inl rfl⟩
      | some retry =>
        rw [read] at run
        cases ParseRun.same run
        exact ⟨rfl,.inr ⟨retry,rfl,rfl⟩⟩

/-- An object laid out again among other codegen units: the plan and the inputs are those of the proof. -/
theorem manifest_known {par cache inputs update files} (run : foreign_relink_manifest par cache inputs = ok (.Ok (update,files))) :
    ∃ loaded reads build, bald_input_cache_state.CacheRead.loaded cache = ok (some loaded) ∧
      prove_inputs par cache loaded inputs reads false build = ok (.Ok (update,files)) := by
  unfold foreign_relink_manifest at run
  peel run with o read
  peel run with r supplied
  pass run with loaded is
  subst is
  cases ParseRun.supplied supplied
  peel run with told noting
  peel run with noted lent
  peel run with reads allowed
  peel run with build made
  peel run with proved proving
  refine ⟨loaded,{ reads with noted := noted },build,read,?_⟩
  peel run with r3 mapped
  cases proved with
  | Err refused =>
    cases ParseRun.same mapped
    obtain ⟨_,_,run⟩ := ParseRun.bind_ok.mp run
    simp at run
  | Ok proved =>
    obtain ⟨pair,turned,mapped⟩ := ParseRun.bind_ok.mp mapped
    cases ParseRun.same mapped
    cases ParseRun.same run
    obtain ⟨_,turned,h⟩ := ParseRun.bind_ok.mp turned
    cases ParseRun.same turned
    cases ParseRun.same h
    exact proving

/-- The verdict for a command that is unchanged, or in which only names of inputs changed: a full link, or
the plan and the inputs of the proof. -/
theorem relink_known {par cache direct v} (run : replace_relink par cache direct = ok v) :
    (∃ miss, v = .Full miss) ∨ ∃ loaded command inputs reads build plan files, Read cache direct loaded command inputs ∧
      prove_inputs par cache loaded inputs reads false build = ok (.Ok (plan,files)) ∧ Handed plan files v := by
  unfold replace_relink at run
  peel run with told noting
  peel run with noted lent
  peel run with reads allowed
  unfold foreign_relink_within at run
  peel run with build made
  obtain ⟨⟨r,slot⟩,proving,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨_,miss,rfl⟩ | ⟨loaded,command,inputs,read,s,inner,⟨⟨plan,files⟩,rfl,rfl,_⟩ | ⟨refused,rfl,rfl,_⟩⟩ := proves proving
  · cases ParseRun.same run
    exact .inl ⟨_,rfl⟩
  · exact .inr ⟨loaded,command,inputs,_,build,plan,files,read,inner,handed run⟩
  · cases ParseRun.same run
    exact .inl ⟨_,rfl⟩

/-- What a refused proof leaves for a retry: all of it but the one candidate. -/
private theorem left_known {P : Type} {par cache loaded inputs reads slot} {build : bald_fast_relink_inspect.Build P} {refused retry}
    (run : prove_inputs par cache loaded inputs reads slot build = ok (.Err refused)) (read : refused.read = some retry) :
    inputs.null_only = false ∧ inputs.rename = none ∧ retry.loaded = loaded ∧ ∃ output copied fixed elf candidates,
      bald_input_cache_state.CacheRead.output_path cache = ok (some output) ∧ prove_output par cache loaded output = ok (.Ok copied) ∧
      bald_fast_relink_sweep.sweep par inputs fixed elf = ok (some candidates) ∧
      candidates.val = [⟨retry.check,retry.kind,retry.observed⟩] := by
  have plain {miss : bald_fast_relink_plan.FastRelinkMiss} {r : core.result.Result (bald_fast_relink_plan.NullUpdatePlan × alloc.vec.Vec P) Refused}
      (left : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (bald_fast_relink_plan.NullUpdatePlan × alloc.vec.Vec P)
        Refused.Insts.CoreConvertFromFastRelinkMiss (.Err miss) = ok r) (is : r = .Err refused) : False := by
    obtain ⟨_,made,left⟩ := ParseRun.bind_ok.mp left
    cases ParseRun.same made
    cases ParseRun.same left
    cases is
    simp at read
  unfold prove_inputs at run
  peel run with o found
  peel run with r supplied
  peel run with flow going
  obtain ⟨output,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
  case' inr => exact (plain run rfl).elim
  cases ParseRun.supplied supplied
  dsimp only at run
  peel run with bad refusing
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · peel run with r1 into
    cases ParseRun.same into
    cases ParseRun.same run
    simp at read
  peel run with r1 kept
  peel run with flow going
  obtain ⟨copied,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
  case' inr => exact (plain run rfl).elim
  dsimp only at run
  peel run with _u told
  peel run with fixed asked
  peel run with b2 entry
  peel run with elf chosen
  peel run with o2 swept
  peel run with r2 supplied
  peel run with flow going
  obtain ⟨candidates,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
  case' inr => exact (plain run rfl).elim
  cases ParseRun.supplied supplied
  dsimp only at run
  peel run with _u told
  peel run with inspected looked
  cases inspected with
  | Ok inspection =>
    dsimp only at run
    peel run with i sliced
    peel run with m mapped
    peel run with v copied
    peel run with plan made
    simp at run
  | Err miss =>
  dsimp only at run
  peel run with keep wanted
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  case' inr =>
    cases ParseRun.same run
    simp at read
  subst yes
  peel run with r3 left
  cases ParseRun.same run
  dsimp only at read
  subst read
  have free : inputs.null_only = false ∧ inputs.rename = none := by
    obtain ⟨_,wanted⟩ | ⟨_,wanted⟩ := tested wanted
    case' inr => simp at wanted
    peel wanted with b4 compared
    obtain ⟨_,wanted⟩ | ⟨_,wanted⟩ := tested wanted
    case' inr => simp at wanted
    obtain ⟨_,wanted⟩ | ⟨_,wanted⟩ := tested wanted
    case' inr => simp at wanted
    obtain ⟨_,wanted⟩ | ⟨free,wanted⟩ := tested wanted
    · simp at wanted
    exact ⟨by simpa using free,by simpa [core.option.Option.is_none] using wanted⟩
  unfold kept_read at left
  obtain ⟨one,left⟩ | ⟨_,left⟩ := tested left
  case' inr => simp at left
  peel left with c first
  pick left with seen is
  peel left with check copied1
  peel left with warnings copied2
  cases ParseRun.same left
  have same : check = c.check := by
    simpa [bald_fast_relink_plan.input.FileCheck.Insts.CoreCloneClone.clone,core.clone.impls.CloneShared.clone,lift,
      alloc.borrow.Cow.Insts.CoreCloneClone.clone,bald_input_cache_patch.NoteFields.Insts.CoreCloneClone.clone,eq_comm] using copied1
  subst same
  refine ⟨free.1,free.2,rfl,output,copied,fixed,elf,candidates,found,kept,swept,?_⟩
  have here := MapRun.index_got first
  have length : candidates.val.length = 1 := by simpa [alloc.vec.Vec.deref] using congrArg UScalar.val one
  simp only [alloc.vec.Vec.deref] at here
  obtain ⟨x,single⟩ := List.length_eq_one_iff.mp length
  have : x = c := by simpa [single] using here
  rw [single,this]

/-- A retry reads the one input again whose edit in place failed. With what the first proof found, its verdict
is one for all inputs of an unchanged command. -/
theorem retry_known (order : RelinkInspect.InOrder σ) {P : Type} {par cache direct reads} {build : bald_fast_relink_inspect.Build P} {r retry}
    (first : prove par cache direct reads (some none) build = ok (r,some (some retry)))
    {par1 cache1 v} (run : retry.inspect par1 cache1 = ok (some v)) :
    (∃ miss, v = .Full miss) ∨ ∃ loaded inputs build plan files, Read cache direct loaded .Strict inputs ∧
      RelinkSweep.Whole par cache loaded inputs build files.val ∧ Handed plan files v := by
  obtain ⟨none_,_⟩ | ⟨loaded,command,inputs,read,s,inner,⟨_,rfl,rfl,none_⟩ | ⟨refused,rfl,rfl,none_ | ⟨retry1,given,same⟩⟩⟩ := proves first
  · simp at none_
  · simp at none_
  · simp at none_
  simp only [Option.some.injEq] at same
  subst same
  obtain ⟨free,names,is,output,copied,fixed,elf,candidates,found,kept,swept,single⟩ := left_known inner given
  have command : command = .Strict := by
    cases command with
    | Strict => rfl
    | Rename strict relaxed =>
      obtain ⟨root,_,decoded⟩ := read.inputs
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,plan,here,_⟩ := RelinkRename.renamed_decoded decoded
      simp [names] at here
  subst command
  unfold bald_fast_relink_cache.retry.ReplaceRetry.inspect at run
  peel run with mine asked
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  case' inr => simp at run
  peel run with v1 run1
  cases ParseRun.same run
  unfold bald_fast_relink_cache.retry.ReplaceRetry.verdict at run1
  peel run1 with reads1 allowed
  peel run1 with one sliced
  peel run1 with build1 made
  peel run1 with inspected looked
  peel run1 with still seen
  obtain ⟨_,run1⟩ | ⟨_,run1⟩ := tested run1
  case' inr =>
    cases ParseRun.same run1
    exact .inl ⟨_,rfl⟩
  cases inspected with
  | Err miss =>
    cases ParseRun.same run1
    exact .inl ⟨_,rfl⟩
  | Ok inspection =>
  dsimp only at run1
  peel run1 with i start
  peel run1 with m mapped
  peel run1 with texts gathered
  peel run1 with plan planned
  refine .inr ⟨loaded,inputs,build1,plan,inspection.patch_files,read,?_,handed run1⟩
  obtain ⟨outs,settled,given⟩ := RelinkInspect.inspected order looked
  refine RelinkSweep.swept_whole found kept swept ⟨outs,settled.imp fun c item one => ?_,given⟩ ?_
  · rw [free]
    cases one with
    | streamed kind same => exact .streamed kind same
    | hashed kind got view size hash => exact .hashed kind got view size hash
    | patched _ got hash built => exact .patched rfl got hash built
  · rw [single]
    cases ParseRun.same sliced
    simp [Array.to_slice,Array.make]

#print axioms manifest_known
#print axioms relink_known
#print axioms retry_known
end RelinkCalls
end bald_fast_relink_cache
