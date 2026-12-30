import AssembledTables

/-! `precompute_pipelined` takes the tables that threads made while they read the archives, and scans only the files that have none. It keeps the same as
`precompute`. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_pre bald_par
open bald_input_types (ObjectFile)
open ScanFrames (split)
open PartialLoop (pushed)
open AssembledTables
namespace PipelinedTables
set_option linter.unusedSimpArgs false
-- Some steps are for one of the two overflow modes only.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What a thread left for the input with this number. -/
def left_ (slots : alloc.vec.Vec (RaceOnce (Option FilePre))) (input : Std.Usize) : Option FilePre := (slots.val[input.val]?).bind fun cell => cell.value.join

/-- The files of these pairs that no thread scanned. -/
def rest (slots : alloc.vec.Vec (RaceOnce (Option FilePre))) (pairs : List (ObjectFile × Std.Usize)) : List ObjectFile :=
  pairs.filterMap fun (o,i) => if (left_ slots i).isNone then some o else none

private theorem slice_step {T : Type} {s : Slice T} {i : Nat} {r} (h : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok r) :
    (r = (none,⟨s,i⟩) ∧ s.val.length ≤ i) ∨ ∃ x, s.val[i]? = some x ∧ r = (some x,⟨s,i+1⟩) := by
  cases here : s.val.drop i with
  | nil =>
    rw [LoopRounds.noItem s i here] at h
    exact .inl ⟨(ok_injective h).symm,List.drop_eq_nil_iff.mp here⟩
  | cons x xs =>
    rw [(LoopRounds.item s i x xs here).1] at h
    exact .inr ⟨x,by rw [← List.head?_drop,here]; rfl,(ok_injective h).symm⟩

/-! Only with overflow checks, the loop also returns the tables that are left over, since Bald asserts that there are none. -/

private class Ends (T : Type) where
  tables : T → alloc.vec.Vec FilePre
  stopped : T → Option (core.result.Result GcPre anyhow.Error)
private instance {I : Type} : Ends (I × alloc.vec.Vec FilePre × Option (core.result.Result GcPre anyhow.Error)) := ⟨fun x => x.2.1,fun x => x.2.2⟩
private instance : Ends (alloc.vec.Vec FilePre × Option (core.result.Result GcPre anyhow.Error)) := ⟨fun x => x.1,fun x => x.2⟩

/-- The loop that puts the tables together. -/
private theorem merged {storage : bald_input_storage.LinkStorage (σ := σ)} {cache : bald_input_cache_state.CacheRecorder} {files : List ObjectFile} {indices : Slice Std.Usize}
    {slots : alloc.vec.Vec (RaceOnce (Option FilePre))} (same : indices.val.length = files.length)
    (filled : ∀ (i : Nat) obj input f, files[i]? = some obj → indices.val[i]? = some input → left_ slots input = some f → Scan storage cache obj f)
    {computed per_file : alloc.vec.Vec FilePre} (empty : per_file.val = []) (scans : List.Forall₂ (Scan storage cache) (rest slots (files.zip indices.val)) computed.val)
    {out} (run : precompute_pipelined_loop0_loop0 ⟨indices,0⟩ slots computed per_file = ok out) :
    (∃ e, Ends.stopped out = some (.Err e)) ∨ Ends.stopped out = none ∧ List.Forall₂ (Scan storage cache) files (Ends.tables out).val := by
  unfold precompute_pipelined_loop0_loop0 at run
  refine PartialLoop.returns (inv := fun (x : core.slice.iter.Iter Std.Usize × alloc.vec.Vec FilePre × alloc.vec.Vec FilePre) => x.1.slice = indices ∧ x.1.i ≤ files.length ∧ List.Forall₂ (Scan storage cache) (files.take x.1.i) x.2.2.val ∧
      List.Forall₂ (Scan storage cache) (rest slots ((files.zip indices.val).drop x.1.i)) x.2.1.val)
    (post := fun out => (∃ e, Ends.stopped out = some (.Err e)) ∨ Ends.stopped out = none ∧ List.Forall₂ (Scan storage cache) files (Ends.tables out).val) ?_
    ⟨rfl,Nat.zero_le _,by simp [empty],by simpa using scans⟩ run
  rintro ⟨⟨s,k⟩,computed,per_file⟩ r ⟨rfl,le,done_,more⟩ one
  dsimp only at le done_ more one
  unfold precompute_pipelined_loop0_loop0.body at one
  obtain ⟨⟨o,it⟩,step,one⟩ := split one
  rcases slice_step step with ⟨eq,past⟩ | ⟨input,here,eq⟩
  · cases eq
    have past : s.val.length ≤ k := past
    have same : s.val.length = files.length := same
    cases ok_injective one
    refine .inr ⟨rfl,?_⟩
    rwa [List.take_of_length_le (by omega)] at done_
  · cases eq
    have low : k < files.length := by rw [← same]; exact (List.getElem?_eq_some_iff.mp here).choose
    obtain ⟨obj,ho⟩ : ∃ obj, files[k]? = some obj := ⟨_,List.getElem?_eq_getElem low⟩
    have pair : (files.zip s.val)[k]? = some (obj,input) := by simp [List.zip,List.getElem?_zipWith,ho,here]
    have next_ : (files.zip s.val).drop k = (obj,input) :: (files.zip s.val).drop (k+1) := by
      rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp pair).choose,(List.getElem?_eq_some_iff.mp pair).choose_spec]
    rw [next_] at more
    have take_ : files.take (k+1) = files.take k ++ [obj] := by rw [List.take_add_one,ho]; rfl
    obtain ⟨cell,at_,one⟩ := split one
    have at_ : slots.val[input.val]? = some cell := PartialLoop.got _ at_
    obtain ⟨_,same1,one⟩ := split one
    cases ok_injective same1
    obtain ⟨_,same1,one⟩ := split one
    cases ok_injective same1
    obtain ⟨o,same1,one⟩ := split one
    have is : left_ slots input = o := by rw [left_,at_]; exact ok_injective same1
    cases o with
    | none =>
      simp only [rest,List.filterMap_cons,is,Option.isNone_none,ite_true] at more
      obtain ⟨⟨o4,computed1⟩,taken,one⟩ := split one
      unfold alloc.vec.into_iter.IteratorIntoIter.next at taken
      split at taken
      · rename_i none_
        rw [none_] at more
        cases more
      · rename_i f fs some_
        cases ok_injective taken
        rw [some_] at more
        cases more with
        | cons first others =>
        obtain ⟨_,same1,one⟩ := split one
        cases ok_injective same1
        obtain ⟨_,same1,one⟩ := split one
        cases ok_injective same1
        obtain ⟨p,push,one⟩ := split one
        cases ok_injective one
        refine ⟨rfl,low,?_,by simpa [rest] using others⟩
        dsimp only
        rw [take_,pushed _ push]
        exact List.rel_append done_ (.cons first .nil)
    | some f =>
      simp only [rest,List.filterMap_cons,is,Option.isNone_some,Bool.false_eq_true,ite_false] at more
      obtain ⟨p,push,one⟩ := split one
      cases ok_injective one
      refine ⟨rfl,low,?_,more⟩
      dsimp only
      rw [take_,pushed _ push]
      exact List.rel_append done_ (.cons (filled k obj input f ho here is) .nil)

set_option hygiene false in
/-- What follows the loop. -/
local macro "told" : tactic => `(tactic| (
  rcases ends with ⟨e,eq⟩ | ⟨eq,all⟩
  · change o1 = _ at eq
    subst eq
    cases ok_injective one
    rintro _ ⟨⟩
  · change o1 = _ at eq
    subst eq
    first
    | (obtain ⟨_,_,one⟩ := split one
       obtain ⟨_,_,one⟩ := split one
       obtain ⟨r1,ran,one⟩ := split one
       cases ok_injective one
       rintro pre rfl
       exact from_scans few fine all ran)
    | (obtain ⟨r1,ran,one⟩ := split one
       cases ok_injective one
       rintro pre rfl
       exact from_scans few fine all ran)))

/-- **`precompute_pipelined` keeps what one scan of each file finds**, if every table that a thread left is one of a scan. `IndexedFiles::new` checks that there are as
many numbers as files. -/
theorem pipelined {par : Par} {storage : bald_input_storage.LinkStorage (σ := σ)} {cache : bald_input_cache_state.CacheRecorder} {files : Slice ObjectFile}
    {indices : Slice Std.Usize} {pipeline : GcPipeline} {pre : GcPre} (few : files.val.length < 2^32) (same : indices.val.length = files.val.length)
    (fine : ∀ obj ∈ files.val, Fine cache obj)
    (filled : ∀ (i : Nat) obj input f, files.val[i]? = some obj → indices.val[i]? = some input → left_ pipeline.slots input = some f → Scan storage cache obj f)
    (run : precompute_pipelined par storage cache ⟨files,indices⟩ pipeline = ok (.Ok pre)) : Kept pre files.val := by
  unfold precompute_pipelined at run
  obtain ⟨_,same1,run⟩ := split run
  cases ok_injective same1
  obtain ⟨_,same1,run⟩ := split run
  obtain ⟨_,same2,same1⟩ := split same1
  cases ok_injective same2
  cases ok_injective same1
  unfold precompute_pipelined_loop0 at run
  have pairs : (files.val.zip indices.val).length = files.val.length := by simp [same]
  refine PartialLoop.returns (inv := fun x => x.1.fst.slice = files ∧ x.1.snd.slice = indices ∧ x.1.snd.i = x.1.fst.i ∧
      x.2.val = rest pipeline.slots ((files.val.zip indices.val).take x.1.fst.i))
    (post := fun r => ∀ pre, r = .Ok pre → Kept pre files.val) ?_ ⟨rfl,rfl,rfl,by simp [rest]⟩ run _ rfl
  rintro ⟨⟨⟨s,k⟩,⟨s',k'⟩⟩,missing⟩ r ⟨e1,e2,e3,sofar⟩ one
  dsimp only at e1 e2 e3 sofar one
  subst e1 e2
  obtain rfl : k = k' := e3.symm
  unfold precompute_pipelined_loop0.body at one
  obtain ⟨⟨o,it⟩,step,one⟩ := split one
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at step
  obtain ⟨⟨oa,a'⟩,step1,step⟩ := split step
  rcases slice_step step1 with ⟨eq,past⟩ | ⟨obj,ho,eq⟩
  · cases eq
    cases ok_injective step
    dsimp only at past one
    rw [List.take_of_length_le (by omega)] at sofar
    split at one
    · obtain ⟨r,ran,one⟩ := split one
      cases ok_injective one
      rintro pre rfl
      exact precomputed few fine ran
    · obtain ⟨_,same1,one⟩ := split one
      cases ok_injective same1
      obtain ⟨_,same1,one⟩ := split one
      cases ok_injective same1
      obtain ⟨r1,results,one⟩ := split one
      obtain ⟨cf,go,one⟩ := split one
      cases r1 with
      | Err e =>
        cases ok_injective go
        obtain ⟨r2,back,one⟩ := split one
        cases ok_injective one
        rintro pre rfl
        exact absurd back (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
      | Ok computed =>
      cases ok_injective go
      have scans := all_scanned (files := missing.slice) (fun _ _ => rfl) results
      have scans : List.Forall₂ (Scan storage cache) (rest pipeline.slots (s.val.zip s'.val)) computed.val := by rw [← sofar]; exact scans
      obtain ⟨_,same1,one⟩ := split one
      cases ok_injective same1
      obtain ⟨_,same1,one⟩ := split one
      cases ok_injective same1
      obtain ⟨out,looped,one⟩ := split one
      have ends := merged same filled (by simp [alloc.vec.Vec.with_capacity]) scans looped
      first
      | obtain ⟨computed1,per_file,o1⟩ : _ × alloc.vec.Vec FilePre × Option _ := out
        told
      | obtain ⟨per_file,o1⟩ : alloc.vec.Vec FilePre × Option _ := out
        told
  · cases eq
    obtain ⟨⟨ob,b'⟩,step2,step⟩ := split step
    rcases slice_step step2 with ⟨eq,past⟩ | ⟨input,here,eq⟩
    · have := (List.getElem?_eq_some_iff.mp ho).choose
      omega
    cases eq
    cases ok_injective step
    have pair : (s.val.zip s'.val)[k]? = some (obj,input) := by simp [List.zip,List.getElem?_zipWith,ho,here]
    have take_ : (s.val.zip s'.val).take (k+1) = (s.val.zip s'.val).take k ++ [(obj,input)] := by rw [List.take_add_one,pair]; rfl
    dsimp only at one
    obtain ⟨o1,got_,one⟩ := split one
    obtain ⟨r1,same1,one⟩ := split one
    cases ok_injective same1
    obtain ⟨cf,go,one⟩ := split one
    have at_ : pipeline.slots.val[input.val]? = o1 := by
      have := ok_injective got_
      simpa [core.slice.index.Usize.get,alloc.vec.Vec.deref] using this
    cases o1 with
    | none =>
      cases ok_injective go
      obtain ⟨r2,back,one⟩ := split one
      cases ok_injective one
      rintro pre rfl
      exact absurd back (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    | some cell =>
    cases ok_injective go
    obtain ⟨_,same1,one⟩ := split one
    cases ok_injective same1
    obtain ⟨_,same1,one⟩ := split one
    cases ok_injective same1
    obtain ⟨o,same1,one⟩ := split one
    have is : left_ pipeline.slots input = o := by rw [left_,at_]; exact ok_injective same1
    cases o with
    | none =>
      simp only [core.option.Option.is_none,Option.isNone_none,ite_true] at one
      obtain ⟨m,push,one⟩ := split one
      cases ok_injective one
      refine ⟨rfl,rfl,rfl,?_⟩
      dsimp only
      rw [take_,pushed _ push,sofar]
      simp [rest,is]
    | some f =>
      simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false] at one
      cases ok_injective one
      refine ⟨rfl,rfl,rfl,?_⟩
      dsimp only
      rw [take_,sofar]
      simp [rest,is]

#print axioms pipelined
end PipelinedTables
