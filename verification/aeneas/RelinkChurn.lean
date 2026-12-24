import RelinkRename

/-! Inputs that come and go. When only rustc's codegen units changed on the command line, a relink pairs
the inputs by their stable names. Those that have no pair are gone, and the others are all checked. -/
open Aeneas Aeneas.Std Result ParseRun
open core.iter.traits.iterator
open std.collections.hash.map (HashMap)
namespace bald_fast_relink_cache
open bald_fast_relink_plan.input (FileCheck)
open RelinkRename (Exact target)
namespace RelinkChurn
variable {σ : Type} [Foreign σ] [Calls σ]

/-- An old input has the fate of its stable name: where the new command has that name, or nowhere. -/
structure Fated {K N : Type} [DecidableEq K] [DecidableEq N] (old : Slice K) (names : Slice N) (now : HashMap N K)
    (fates : HashMap K (Option K)) : Prop where
  known : ∀ (i : Nat) path, old.val[i]? = some path → ∃ name_, names.val[i]? = some name_ ∧
    target fates path = some (target now name_)
  others : ∀ path, path ∉ old.val → target fates path = none

theorem fates_known {K N : Type} [DecidableEq K] [DecidableEq N] {copy : core.marker.Copy K} {eq : core.cmp.Eq K}
    {hash : core.hash.Hash K} {eq1 : core.cmp.Eq N} {hash1 : core.hash.Hash N} (exact1 : Exact eq1)
    {old : Slice K} {names : Slice N} {now : HashMap N K} {fates} (apart : old.val.Nodup)
    (run : manifest.fates copy eq hash eq1 hash1 old names now = ok fates) : Fated old names now fates := by
  unfold manifest.fates at run
  peel run with start fresh
  cases ParseRun.same fresh
  peel run with i sliced
  cases ParseRun.same sliced
  peel run with iter counted
  cases ParseRun.same counted
  unfold manifest.fates_loop at run
  refine PartialLoop.returns (fun (iter,fates) => iter.iter.slice = old ∧ iter.count.val = iter.iter.i ∧
      (∀ (i : Nat) path, i < iter.iter.i → old.val[i]? = some path → ∃ name_, names.val[i]? = some name_ ∧
        target fates path = some (target now name_)) ∧ ∀ path, path ∉ old.val → target fates path = none)
    (fun fates => Fated old names now fates) ?_ ⟨rfl,rfl,by simp,by simp [RelinkRename.target]⟩ run
  rintro ⟨iter,fates⟩ r ⟨rfl,count,known,others⟩ step
  unfold manifest.fates_loop.body at step
  obtain ⟨⟨o,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨rfl,over⟩ | ⟨path,rfl,here,moved,counts⟩ := RelinkRename.enumerated taken
  · cases ParseRun.same step
    exact ⟨fun i path at_ => known i path (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 over) at_,others⟩
  peel step with name_ indexed
  peel step with o1 looked
  cases ParseRun.same ((RelinkRename.get exact1 now name_).symm.trans looked)
  peel step with o2 copied
  have copied : o2 = target now name_ := by
    cases found : target now name_ <;> simpa [found,core.option.Option.copied] using copied.symm
  subst copied
  obtain ⟨⟨_,fates1⟩,putting,step⟩ := ParseRun.bind_ok.mp step
  cases ParseRun.same step
  have put := RelinkRename.inserted putting
  have place := RelinkRename.index_got indexed
  rw [count] at place
  refine ⟨by rw [moved],by rw [moved,counts,count],?_,fun other away => ?_⟩
  · intro i other before at_
    rw [moved] at before
    obtain earlier | rfl := Nat.lt_succ_iff_lt_or_eq.mp before
    · obtain ⟨n,named,found⟩ := known i other earlier at_
      have : other ≠ path := by
        rintro rfl
        obtain ⟨a,x⟩ := List.getElem?_eq_some_iff.mp at_
        obtain ⟨b,y⟩ := List.getElem?_eq_some_iff.mp here
        exact absurd ((List.Nodup.getElem_inj_iff apart).mp (x.trans y.symm)) (Nat.ne_of_lt earlier)
      exact ⟨n,named,by rw [put]; simp [this,found]⟩
    · cases here.symm.trans at_
      exact ⟨_,place,by rw [put]; simp⟩
  · have : other ≠ path := by
      rintro rfl
      exact away (List.mem_of_getElem? here)
    rw [put]
    simp [this,others other away]

/-- What is left of an input. -/
def left (fates : HashMap Str (Option Str)) (file : FileCheck) : Option FileCheck :=
  match target fates file.cache_path with
  | some none => none
  | none => some file
  | some (some path) => if path = file.cache_path then some file
      else some { file with path, disk_path := .Borrowed path, renamed := true }

/-- Where an input is now, if it is not gone. -/
def move (fates : HashMap Str (Option Str)) (path : Str) : Str := (target fates path).join.getD path

/-- The check that is left of a note. -/
structure Kept (fates : HashMap Str (Option Str)) (note : bald_input_cache_notes.CacheNoteView) (check : FileCheck) : Prop where
  cached : check.cache_path = note.path
  path : check.path = move fates note.path
  size : check.size = note.size
  modified : check.mtime_ns = note.mtime_ns
  stamp : check.stamp = note.stamp
  hash : check.chash = note.content_hash

omit [Calls σ] in
theorem left_known {fates : HashMap Str (Option Str)} {note file} (of : RelinkManifest.Of note file) :
    target fates note.path = some none ∨ ∃ check, left fates file = some check ∧ Kept fates note check := by
  unfold left
  rw [of.cached]
  cases found : target fates note.path with
  | none => exact .inr ⟨file,rfl,of.cached,by simp [move,found,of.path],of.size,of.modified,of.stamp,of.hash⟩
  | some fate =>
    cases fate with
    | none => exact .inl rfl
    | some path =>
      by_cases same : path = note.path
      · exact .inr ⟨file,by simp [same],of.cached,by simp [move,found,of.path,same],of.size,of.modified,of.stamp,of.hash⟩
      · exact .inr ⟨{ file with cache_path := note.path, path, disk_path := .Borrowed path, renamed := true },
          by simp only [same,ite_false],rfl,by simp [move,found],of.size,of.modified,of.stamp,of.hash⟩

omit [Calls σ] in
theorem churned_known {files out} {fates : HashMap Str (Option Str)} (run : manifest.churned files fates = ok out) :
    out.val = files.val.filterMap (left fates) := by
  unfold manifest.churned at run
  peel run with iter into
  cases ParseRun.same into
  peel run with fm mapped
  cases ParseRun.same mapped
  have all := (Iterator.Yields.ofVec files).filterMap
    manifest.churned.closure.Insts.CoreOpsFunctionFnMutTupleFileCheckOptionFileCheck fates (left fates) (by
      intro file _
      have looked : HashMap.get (Shared0T.Insts.CoreBorrowBorrow Str) Str.Insts.CoreCmpEq fates file.cache_path =
          ok (target fates file.cache_path) :=
        HashMap.get.spec _ _ fates _ id (fun _ _ => rfl) fun x => RelinkRename.names_exact _ x
      refine ParseRun.bind_ok.mpr ⟨_,looked,?_⟩
      unfold left
      rcases target fates file.cache_path with _ | _ | path
      · rfl
      · rfl
      · refine ParseRun.bind_ok.mpr ⟨_,rfl,?_⟩
        by_cases same : path = file.cache_path <;> simp [same])
  obtain ⟨w,eq,values⟩ := all.collect (Nat.le_trans (List.length_filterMap_le _ _) files.property)
  rw [← values]
  exact congrArg _ (ParseRun.same (run.symm.trans eq))

#print axioms fates_known
#print axioms churned_known
end RelinkChurn
end bald_fast_relink_cache
