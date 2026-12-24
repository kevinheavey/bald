import RelinkInspect
import ParLaws

/-! What it means that a relink has proved the inputs of the cached link: each is unchanged, or a patch was
built from its new bytes, and the output and the missing files were checked too. -/
open Aeneas Aeneas.Std Result ParseRun
open core.iter.traits.iterator
namespace bald_fast_relink_cache
open bald_fast_relink_inspect (Build Inspected)
open bald_fast_relink_plan.input (Candidate FileCheck InputManifest)
open RelinkInspect (InOrder Settled)
namespace RelinkSweep

/-- Collecting options in order gives a list only if no answer is missing. -/
private theorem collected {I T U F : Type} {it : Iterator I T} {fn : core.ops.function.FnMut F T (Option U)} {f : F}
    (still : ∀ {x o f'}, fn.call_mut f x = ok (o,f') → f' = f) {i xs} (all : it.Yields i xs) :
    ∀ {acc v}, core.option.collectVec (IteratorMap it fn) ⟨i,f⟩ acc = ok (some v) →
      ∃ ys, List.Forall₂ (fun x y => fn.call_mut f x = ok (some y,f)) xs ys ∧ v.val = acc.reverse ++ ys := by
  induction all with
  | nil stop =>
    intro acc v run
    rw [core.option.collectVec.eq_1] at run
    simp only [core.iter.adapters.map.Map.next,stop] at run
    split at run <;> simp at run
    exact ⟨[],.nil,by simp [← run]⟩
  | @cons i j x xs step _ ih =>
    intro acc v run
    rw [core.option.collectVec.eq_1] at run
    simp only [core.iter.adapters.map.Map.next,step] at run
    obtain ⟨⟨o,state⟩,next,run⟩ := ParseRun.bind_ok.mp run
    obtain ⟨_,first,next⟩ := ParseRun.bind_ok.mp next
    cases ParseRun.same first
    obtain ⟨⟨b,f'⟩,called,next⟩ := ParseRun.bind_ok.mp next
    cases ParseRun.same next
    cases still called
    cases b with
    | none => simp at run
    | some y =>
      obtain ⟨ys,made,whole⟩ := ih run
      exact ⟨y :: ys,.cons called made,by simpa using whole⟩

open bald_par ParLaws in
/-- The same for Rayon, whose items are cut into runs. -/
private theorem collected_par {S T U F : Type} {inst : rayon.iter.ParallelIterator S T} {i : S} {xs : List T}
    (h : Gives inst i xs) (fn : core.ops.function.Fn F T (Option U)) (f : F) {v : alloc.vec.Vec U}
    (ran : rayon.iter.ParallelIterator.collect.default (rayon.iter.map.Map.Insts.RayonIterParallelIterator inst fn)
      (core.option.Option.Insts.RayonIterFromParallelIteratorOption (alloc.vec.Vec.Insts.RayonIterFromParallelIterator U))
      ⟨i,f⟩ = ok (some v)) :
    ∃ ys, List.Forall₂ (fun x y => fn.call f x = ok (some y)) xs ys ∧ v.val = ys := by
  obtain ⟨r,drive,rfl⟩ := h
  simp only [rayon.iter.ParallelIterator.collect.default,rayon.iter.map.Map.Insts.RayonIterParallelIterator,drive,
    Items.mapRuns] at ran
  obtain ⟨answers,mapped,ran⟩ := ParseRun.bind_ok.mp ran
  obtain ⟨_,first,mapped⟩ := ParseRun.bind_ok.mp mapped
  cases ParseRun.same first
  obtain ⟨runs,made,mapped⟩ := ParseRun.bind_ok.mp mapped
  cases ParseRun.same mapped
  have answered := mapRuns_each _ _ _ made
  simp only [core.option.Option.Insts.RayonIterFromParallelIteratorOption] at ran
  obtain ⟨whole,ran⟩ | ⟨_,ran⟩ := tested ran
  case' inr => simp at ran
  obtain ⟨kept,filtered,ran⟩ := ParseRun.bind_ok.mp ran
  obtain ⟨out,put,ran⟩ := ParseRun.bind_ok.mp ran
  cases ParseRun.same ran
  obtain ⟨runs',again,mapped⟩ := ParseRun.bind_ok.mp filtered
  cases ParseRun.same mapped
  obtain ⟨other,same,items⟩ := mapRuns_ok (fun _ (xs : List (Option U)) => ok (xs.filterMap id))
    (fun _ xs ys out h => ⟨_,_,rfl,rfl,by simpa using (ParseRun.same h).symm⟩) runs 0 _ rfl
  cases ParseRun.same (same.symm.trans again)
  have values : v.val = runs.items.filterMap id := by
    have put : vec runs'.items = ok v := put
    unfold vec at put
    split at put
    · rw [← ParseRun.same put,← items]; simp
    · simp at put
  have pairs : ∀ {xs : List T} {os : List (Option U)}, each (fn.call f) xs = ok os → os.all Option.isSome = true →
      List.Forall₂ (fun x y => fn.call f x = ok (some y)) xs (os.filterMap id) := by
    intro xs
    induction xs with
    | nil => intro os run _; cases ParseRun.same run; exact .nil
    | cons x xs ih =>
      intro os run every
      obtain ⟨o,called,run⟩ := ParseRun.bind_ok.mp run
      obtain ⟨rest,more,run⟩ := ParseRun.bind_ok.mp run
      cases ParseRun.same run
      cases o with
      | none => simp at every
      | some y => exact .cons called (ih more (by simpa using every))
  exact ⟨_,pairs answered (by simpa [Items.all] using whole),values⟩

private theorem zipped {A B I J : Type} {it : Iterator I A} {jt : Iterator J B} {i j xs ys} (all : it.Yields i xs) :
    jt.Yields j ys → xs.length = ys.length →
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair it jt).Yields ⟨i,j⟩ (xs.zip ys) := by
  induction all generalizing j ys with
  | @nil s t stop =>
    intro _ _
    exact .nil (t := ⟨t,j⟩) (by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,stop])
  | cons step _ ih =>
    intro other count
    cases other with
    | nil _ => simp at count
    | cons next rest =>
      exact .cons (by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,next])
        (ih rest (by simpa using count))

variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Verdict := bald_fast_relink_sweep.FileVerdict × Option bald_input_name.MetadataIdentity

/-- The candidate that a verdict makes of a file. -/
def candidate (pair : FileCheck × Verdict) : Option Candidate :=
  match pair.2.1 with
  | .Unchanged => none
  | .Candidate kind => some ⟨pair.1,kind,pair.2.2⟩

omit [Calls σ] in
private theorem changed_known {manifest : InputManifest} {verdicts holds v}
    (count : ∀ all, verdicts = some all → manifest.files.val.length = all.val.length)
    (run : bald_fast_relink_sweep.changed manifest verdicts holds = ok (some v)) :
    holds = true ∧ ∃ all, verdicts = some all ∧ v.val = (manifest.files.val.zip all.val).filterMap candidate := by
  unfold bald_fast_relink_sweep.changed at run
  pick run with all is
  subst is
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  case' inr => simp at run
  refine ⟨yes,all,rfl,?_⟩
  peel run with i sliced
  peel run with z zipping
  peel run with fm mapped
  peel run with out made
  cases ParseRun.same run
  cases ParseRun.same sliced
  obtain ⟨_,into,zipping⟩ := ParseRun.bind_ok.mp zipping
  cases ParseRun.same into
  cases ParseRun.same zipping
  cases ParseRun.same mapped
  have left := Iterator.Yields.ofSlice (alloc.vec.Vec.deref manifest.files) 0
  have files : (alloc.vec.Vec.deref manifest.files).val.drop 0 = manifest.files.val := by simp [alloc.vec.Vec.deref]
  rw [files] at left
  have pairs := (zipped left (Iterator.Yields.ofVec all) (count _ rfl)).filterMap
    bald_fast_relink_sweep.changed.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0FileCheckPairFileVerdictOptionMetadataIdentityOptionCandidate ()
    candidate (by rintro ⟨check,verdict,seen⟩ _; cases verdict <;> rfl)
  obtain ⟨w,eq,values⟩ := pairs.collect (by
    refine Nat.le_trans (List.length_filterMap_le _ _) ?_
    rw [List.length_zip]
    exact Nat.le_trans (Nat.min_le_left _ _) manifest.files.property)
  rw [← values]
  exact congrArg _ (ParseRun.same (made.symm.trans eq))

/-- Every input of the cached link has a verdict, and the ones whose contents have to be compared are
all handed on. -/
theorem sweep_known {par} {manifest : InputManifest} {fixed elf v} (run : bald_fast_relink_sweep.sweep par manifest fixed elf = ok (some v)) :
    (∃ pool, bald_fast_relink_absent.hold pool (alloc.vec.Vec.deref manifest.misses) = ok true) ∧
    ∃ all : List Verdict, List.Forall₂ (fun check verdict => bald_fast_relink_sweep.file_verdict check fixed elf = ok (some verdict))
      manifest.files.val all ∧ v.val = (manifest.files.val.zip all).filterMap candidate := by
  unfold bald_fast_relink_sweep.sweep at run
  peel run with pool chosen
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · peel run with i sourced
    cases ParseRun.same sourced
    peel run with m mapped
    cases ParseRun.same mapped
    peel run with verdicts judged
    peel run with holds missing
    have known : ∀ all, verdicts = some all → List.Forall₂ (fun check verdict =>
        bald_fast_relink_sweep.file_verdict check fixed elf = ok (some verdict)) manifest.files.val all.val := by
      rintro all rfl
      obtain ⟨ys,made,values⟩ := collected_par (ParLaws.gives_iter _ _) _ _ judged
      exact values ▸ made
    obtain ⟨yes,all,rfl,values⟩ := changed_known (fun all eq => (known all eq).length_eq) run
    exact ⟨⟨_,yes ▸ missing⟩,_,known _ rfl,values⟩
  · peel run with i sourced
    cases ParseRun.same sourced
    peel run with m mapped
    cases ParseRun.same mapped
    peel run with verdicts judged
    peel run with holds missing
    have known : ∀ all, verdicts = some all → List.Forall₂ (fun check verdict =>
        bald_fast_relink_sweep.file_verdict check fixed elf = ok (some verdict)) manifest.files.val all.val := by
      rintro all rfl
      have left := Iterator.Yields.ofSlice (alloc.vec.Vec.deref manifest.files) 0
      have files : (alloc.vec.Vec.deref manifest.files).val.drop 0 = manifest.files.val := by simp [alloc.vec.Vec.deref]
      rw [files] at left
      obtain ⟨_,into,judged⟩ := ParseRun.bind_ok.mp judged
      cases ParseRun.same into
      obtain ⟨ys,made,values⟩ := collected
        (fn := bald_fast_relink_sweep.sweep.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3FileCheckOptionPairFileVerdictOptionMetadataIdentity)
        (fun h => by
          obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h
          cases ParseRun.same h
          rfl) left (acc := []) judged
      rw [List.reverse_nil,List.nil_append] at values
      rw [values]
      refine made.imp fun check verdict called => ?_
      obtain ⟨_,found,called⟩ := ParseRun.bind_ok.mp called
      cases ParseRun.same called
      exact found
    obtain ⟨yes,all,rfl,values⟩ := changed_known (fun all eq => (known all eq).length_eq) run
    exact ⟨⟨_,yes ▸ missing⟩,_,known _ rfl,values⟩

/-- How Bald knows an input when it reuses or patches the output. -/
inductive Checked {P : Type} (closed : Bool) (build : Build P) (patches : List P) (fixed : Bool)
    (elf : Option bald_input_cache_format.Loaded) (check : FileCheck) : Prop where
  /-- Its size and times say that it is unchanged. -/
  | swept {seen} (same : bald_fast_relink_sweep.file_verdict check fixed elf = ok (some (.Unchanged,seen)))
  /-- It was read, or hashed piece by piece. If it changed, its patch is among those returned. -/
  | read {c item} (is : c.check = check) (settled : Settled closed build c item)
      (here : ∀ patch, item = .Patch patch → patch ∈ patches)

private theorem taken {A B : Type} {R : A → B → Prop} : ∀ {xs ys}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y ∧ (x,y) ∈ xs.zip ys
  | _, _, .cons first rest, x, mem => by
    obtain rfl | mem := List.mem_cons.mp mem
    · exact ⟨_,by simp,first,by simp⟩
    · obtain ⟨y,here,known,pair⟩ := taken rest x mem
      exact ⟨y,by simp [here],known,by simp [pair]⟩

variable (order : InOrder σ)
include order

/-- No input is left out, the output was checked, and no file has appeared where there was none. The plan
keeps the list of the new names. -/
theorem inputs_proved {P : Type} {par cache loaded} {manifest : InputManifest} {reads retry} {build : Build P} {plan patches}
    (run : prove_inputs par cache loaded manifest reads retry build = ok (.Ok (plan,patches))) :
    (∃ output copied, bald_input_cache_state.CacheRead.output_path cache = ok (some output) ∧
      prove_output par cache loaded output = ok (.Ok copied)) ∧
    (∃ pool, bald_fast_relink_absent.hold pool (alloc.vec.Vec.deref manifest.misses) = ok true) ∧
    (∃ fixed elf, ∀ check ∈ manifest.files.val, Checked manifest.null_only build patches.val fixed elf check) ∧
    ∃ repairs copied told, bald_fast_relink_plan.NullUpdatePlan.new repairs manifest.rename copied told = ok plan := by
  unfold prove_inputs at run
  peel run with o found
  peel run with r supplied
  pass run with output is
  subst is
  cases ParseRun.supplied supplied
  have finish {copied candidates fixed elf count renamed reads inspection patches}
      (kept : prove_output par cache loaded output = ok (.Ok copied))
      (swept : bald_fast_relink_sweep.sweep par manifest fixed elf = ok (some candidates))
      (closed : reads.null_only = manifest.null_only)
      (looked : bald_fast_relink_inspect.inspect par loaded (alloc.vec.Vec.deref candidates) count renamed reads build =
        ok (.Ok inspection)) (is : inspection.patch_files = patches) :
      (∃ output copied, bald_input_cache_state.CacheRead.output_path cache = ok (some output) ∧
        prove_output par cache loaded output = ok (.Ok copied)) ∧
      (∃ pool, bald_fast_relink_absent.hold pool (alloc.vec.Vec.deref manifest.misses) = ok true) ∧
      ∃ fixed elf, ∀ check ∈ manifest.files.val, Checked manifest.null_only build patches.val fixed elf check := by
    subst is
    obtain ⟨missing,all,judged,values⟩ := sweep_known swept
    obtain ⟨outs,settled,given⟩ := RelinkInspect.inspected order looked
    refine ⟨⟨output,copied,found,kept⟩,missing,fixed,elf,fun check mem => ?_⟩
    obtain ⟨⟨verdict,seen⟩,_,known,pair⟩ := taken judged check mem
    cases verdict with
    | Unchanged => exact .swept known
    | Candidate kind =>
      have mine : (⟨check,kind,seen⟩ : Candidate) ∈ (alloc.vec.Vec.deref candidates).val := by
        have : (alloc.vec.Vec.deref candidates).val = candidates.val := by simp [alloc.vec.Vec.deref]
        rw [this,values,List.mem_filterMap]
        exact ⟨_,pair,rfl⟩
      obtain ⟨item,inside,known,_⟩ := taken settled _ mine
      refine .read rfl (closed ▸ known) fun patch eq => ?_
      rw [given.patches,RelinkInspect.patches,List.mem_filterMap]
      exact ⟨item,inside,by rw [eq]⟩
  peel run with bad refused
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · peel run with r1 into
    simp at run
  peel run with r1 kept
  pass run with copied is
  subst is
  peel run with _u told
  peel run with fixed asked
  peel run with plain chosen
  peel run with elf given
  peel run with o2 swept
  peel run with r2 supplied
  pass run with candidates is
  subst is
  cases ParseRun.supplied supplied
  peel run with _u told
  peel run with inspected looked
  cases inspected with
  | Err miss =>
    dsimp only at run
    peel run with keep wanted
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · peel run with read left
      simp at run
    · simp at run
  | Ok inspection =>
    dsimp only at run
    peel run with i sliced
    peel run with m mapped
    peel run with v copied
    peel run with plan made
    cases ParseRun.same run
    obtain ⟨output,missing,all⟩ := finish kept swept rfl looked rfl
    exact ⟨output,missing,all,_,_,_,made⟩

#print axioms sweep_known
#print axioms inputs_proved
end RelinkSweep
end bald_fast_relink_cache
