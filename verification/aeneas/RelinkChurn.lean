import RelinkRename

/-! Inputs that come and go. When only rustc's codegen units changed on the command line, a relink pairs
the inputs by their stable names. Those that have no pair are gone, and the others are all checked. -/
open Aeneas Aeneas.Std Result ParseRun
open core.iter.traits.iterator
open std.collections.hash.map (HashMap)
namespace bald_fast_relink_cache
open bald_fast_relink_plan.input (FileCheck)
open MapRun (Exact stands)
namespace RelinkChurn
variable {σ : Type} [Foreign σ] [Calls σ]

/-- An old input has the fate of its stable name: where the new command has that name, or nowhere. It has
none if it stays where it is. -/
structure Fated {K N : Type} [DecidableEq K] [DecidableEq N] (old : Slice K) (names : Slice N) (now : HashMap N K)
    (fates : HashMap K (Option K)) : Prop where
  known : ∀ (i : Nat) path, old.val[i]? = some path → ∃ name_, names.val[i]? = some name_ ∧
    stands fates path = if stands now name_ = some path then none else some (stands now name_)
  others : ∀ path, path ∉ old.val → stands fates path = none

theorem fates_known {K N : Type} [DecidableEq K] [DecidableEq N] {copy : core.marker.Copy K} {eq : core.cmp.Eq K}
    {hash : core.hash.Hash K} {eq1 : core.cmp.Eq N} {hash1 : core.hash.Hash N} (exact : Exact eq) (exact1 : Exact eq1)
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
        stands fates path = if stands now name_ = some path then none else some (stands now name_)) ∧
      (∀ (i : Nat) path, iter.iter.i ≤ i → old.val[i]? = some path → stands fates path = none) ∧ ∀ path, path ∉ old.val → stands fates path = none)
    (fun fates => Fated old names now fates) ?_ ⟨rfl,rfl,by simp,by simp [MapRun.stands],by simp [MapRun.stands]⟩ run
  rintro ⟨iter,fates⟩ r ⟨rfl,count,known,later,others⟩ step
  unfold manifest.fates_loop.body at step
  obtain ⟨⟨o,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨rfl,over⟩ | ⟨path,rfl,here,moved,counts⟩ := MapRun.enumerated taken
  · cases ParseRun.same step
    exact ⟨fun i path at_ => known i path (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 over) at_,others⟩
  peel step with name_ indexed
  peel step with o1 looked
  cases ParseRun.same ((MapRun.get exact1 now name_).symm.trans looked)
  have place := MapRun.index_got indexed
  rw [count] at place
  have apart_ {i : Nat} {other} (at_ : iter.iter.slice.val[i]? = some other) (ne : i ≠ iter.iter.i) : other ≠ path := by
    rintro rfl
    obtain ⟨a,x⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨b,y⟩ := List.getElem?_eq_some_iff.mp here
    exact ne ((List.Nodup.getElem_inj_iff apart).mp (x.trans y.symm))
  have more {fates1} (put : ∀ x, stands fates1 x = if x = path then
      (if stands now name_ = some path then none else some (stands now name_)) else stands fates x) :
      iter1.iter.slice = iter.iter.slice ∧ iter1.count.val = iter1.iter.i ∧
      (∀ (i : Nat) path, i < iter1.iter.i → iter.iter.slice.val[i]? = some path → ∃ name_, names.val[i]? = some name_ ∧
        stands fates1 path = if stands now name_ = some path then none else some (stands now name_)) ∧
      (∀ (i : Nat) path, iter1.iter.i ≤ i → iter.iter.slice.val[i]? = some path → stands fates1 path = none) ∧
      ∀ path, path ∉ iter.iter.slice.val → stands fates1 path = none := by
    refine ⟨by rw [moved],by rw [moved,counts,count],?_,?_,fun other away => ?_⟩
    · intro i other before at_
      rw [moved] at before
      obtain earlier | rfl := Nat.lt_succ_iff_lt_or_eq.mp before
      · obtain ⟨n,named,found⟩ := known i other earlier at_
        exact ⟨n,named,by rw [put,ite_eq_right (apart_ at_ (Nat.ne_of_lt earlier)),found]⟩
      · cases here.symm.trans at_
        exact ⟨_,place,by rw [put,ite_eq_left rfl]⟩
    · intro i other after at_
      rw [moved] at after
      rw [put,ite_eq_right (apart_ at_ (Nat.ne_of_gt after))]
      exact later i other (Nat.le_of_lt after) at_
    · rw [put,ite_eq_right,others other away]
      rintro rfl
      exact away (List.mem_of_getElem? here)
  have old_ := later _ _ (Nat.le_refl _) here
  cases found : stands now name_ with
  | none =>
    rw [found] at step
    peel step with o2 copied
    obtain rfl : o2 = none := by simpa [core.option.Option.copied] using copied.symm
    obtain ⟨⟨_,fates1⟩,putting,step⟩ := ParseRun.bind_ok.mp step
    cases ParseRun.same step
    exact more fun x => by rw [RelinkRename.inserted putting,found]; rfl
  | some new =>
    rw [found] at step
    peel step with same compared
    cases ParseRun.same ((exact new path).symm.trans compared)
    obtain ⟨yes,step⟩ | ⟨no,step⟩ := tested step
    · cases ParseRun.same step
      refine more fun x => ?_
      split
      · rename_i eq
        rw [eq,old_,found,ite_eq_left (by simpa using yes)]
      · rfl
    · peel step with o2 copied
      obtain rfl : o2 = some new := by simpa [core.option.Option.copied] using copied.symm
      obtain ⟨⟨_,fates1⟩,putting,step⟩ := ParseRun.bind_ok.mp step
      cases ParseRun.same step
      have other : some new ≠ some path := by simpa using no
      exact more fun x => by simp only [RelinkRename.inserted putting,found,other,ite_false]

/-- What is left of an input. -/
def left (fates : HashMap Str (Option Str)) (file : FileCheck) : Option FileCheck :=
  match stands fates file.cache_path with
  | some none => none
  | none => some file
  | some (some path) => some { file with path, disk_path := .Borrowed path, renamed := true }

/-- Where an input is now, if it is not gone. -/
def move (fates : HashMap Str (Option Str)) (path : Str) : Str := (stands fates path).join.getD path

/-- The check that is left of a note. -/
structure Kept (fates : HashMap Str (Option Str)) (note : bald_input_cache_notes.CacheNoteView) (check : FileCheck) : Prop where
  cached : check.cache_path = note.path
  path : check.path = move fates note.path
  size : check.size = note.size
  modified : check.mtime_ns = note.mtime_ns
  stamp : check.stamp = note.stamp
  hash : check.chash = note.content_hash
  disk : check.disk_path = .Borrowed check.path

omit [Calls σ] in
theorem left_known {fates : HashMap Str (Option Str)} {note file} (of : RelinkManifest.Read note file) :
    stands fates note.path = some none ∨ ∃ check, left fates file = some check ∧ Kept fates note check := by
  unfold left
  rw [of.cached]
  cases found : stands fates note.path with
  | none => exact .inr ⟨file,rfl,of.cached,by simp [move,found,of.path],of.size,of.modified,of.stamp,of.hash,of.disk.trans (by rw [of.path])⟩
  | some fate =>
    cases fate with
    | none => exact .inl rfl
    | some path =>
      exact .inr ⟨{ file with cache_path := note.path, path, disk_path := .Borrowed path, renamed := true },rfl,rfl,
        by simp [move,found],of.size,of.modified,of.stamp,of.hash,rfl⟩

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
          ok (stands fates file.cache_path) :=
        HashMap.get.spec _ _ fates _ id (fun _ _ => rfl) fun x => RelinkRename.names_exact _ x
      refine ParseRun.bind_ok.mpr ⟨_,looked,?_⟩
      unfold left
      rcases stands fates file.cache_path with _ | _ | path
      · rfl
      · rfl
      · rfl)
  obtain ⟨w,eq,values⟩ := all.collect (Nat.le_trans (List.length_filterMap_le _ _) files.property)
  rw [← values]
  exact congrArg _ (ParseRun.same (run.symm.trans eq))

#print axioms fates_known
#print axioms churned_known
end RelinkChurn
end bald_fast_relink_cache
