import RelinkManifest
import MapRun

/-! Inputs with new names. A relink pairs the old command's inputs with the new ones by their places. It
goes ahead sole if no name stands for two, and then checks each input under its new name. -/
open Aeneas Aeneas.Std Result ParseRun
open core.iter.traits.iterator
open std.collections.hash.map (HashMap)
open MapRun
namespace bald_fast_relink_cache
open bald_fast_relink_plan.input (FileCheck InputManifest)
namespace RelinkRename

/-- Where an input is now. -/
def move {K : Type} [DecidableEq K] (names : HashMap K K) (key : K) : K := (stands names key).getD key

section pairs
variable {K G : Type} [DecidableEq K] {copy : core.marker.Copy K} {eq : core.cmp.Eq K} {hash : core.hash.Hash K}

theorem inserted {V : Type} {names next : HashMap K V} {key value old} {H : Type}
    {build : core.hash.BuildHasher rustc_hash.FxBuildHasher H}
    (run : std.collections.hash.map.HashMap.insert (S := rustc_hash.FxBuildHasher) eq hash build names key value = ok (old,next)) (other : K) :
    stands next other = if other = key then some value else stands names other := by
  obtain ⟨_,_,run⟩ := ParseRun.bind_ok.mp run
  cases ParseRun.same run
  exact newest names key value other

variable {σ : Type} [Foreign σ] [Calls σ]

private theorem agreed (exact : Exact eq) {names next : HashMap K K} {key other yes}
    (run : manifest.agrees copy eq hash names key other = ok (yes,next)) :
    (∀ x, stands next x = if x = key then some other else stands names x) ∧
      (yes = true → ∀ seen, stands names key = some seen → seen = other) := by
  unfold manifest.agrees at run
  obtain ⟨⟨o,names1⟩,putting,run⟩ := ParseRun.bind_ok.mp run
  peel run with b asked
  cases ParseRun.same run
  refine ⟨inserted putting,fun is seen found => ?_⟩
  subst is
  obtain ⟨_,looked,putting⟩ := ParseRun.bind_ok.mp putting
  cases ParseRun.same putting
  cases ParseRun.same ((get exact names key).symm.trans looked)
  rw [found] at asked
  have := (exact seen other).symm.trans asked
  simpa using this

/-- The two tables are each other's inverse. -/
def Inverse (forward reverse : HashMap K K) : Prop := ∀ a b, stands forward a = some b ↔ stands reverse b = some a

structure Paired (old : Slice (K × Std.Usize)) (new : Slice K) (names : HashMap K K) : Prop where
  /-- Each name of the old command stands for the one in its place. -/
  places : ∀ (i : Nat) b, new.val[i]? = some b → ∃ a, old.val[i]? = some a ∧ stands names a.1 = some b
  /-- Nothing else has a new name. -/
  sole : ∀ a b, stands names a = some b → ∃ (i : Nat) (o : Std.Usize), old.val[i]? = some (a,o) ∧ new.val[i]? = some b
  /-- No name stands for two. -/
  apart : ∀ a b c, stands names a = some c → stands names b = some c → a = b

variable {one : core.ops.function.Fn G (K × K) Bool} {refused : G}

theorem paired_known (exact : Exact eq) {old : Slice (K × Std.Usize)} {new : Slice K} {names}
    (run : manifest.paired copy eq hash one old new refused = ok (some names)) : Paired old new names := by
  unfold manifest.paired at run
  peel run with start fresh
  cases ParseRun.same fresh
  peel run with i sliced
  cases ParseRun.same sliced
  peel run with iter counted
  cases ParseRun.same counted
  unfold manifest.paired_loop at run
  refine PartialLoop.returns (fun (iter,forward,reverse) => iter.iter.slice = new ∧ iter.count.val = iter.iter.i ∧
      iter.iter.i ≤ new.val.length ∧ Inverse forward reverse ∧
      (∀ (i : Nat) b, i < iter.iter.i → new.val[i]? = some b → ∃ a, old.val[i]? = some a ∧ stands forward a.1 = some b) ∧
      ∀ a b, stands forward a = some b → ∃ (i : Nat) (o : Std.Usize), old.val[i]? = some (a,o) ∧ new.val[i]? = some b)
    (fun r => ∀ names, r = some names → Paired old new names) ?_
    ⟨rfl,rfl,by simp,by intro a b; simp [stands],by simp,by simp [stands]⟩ run names rfl
  rintro ⟨iter,forward,reverse⟩ r ⟨rfl,count,fits,inverse,places,sole⟩ step
  unfold manifest.paired_loop.body at step
  obtain ⟨⟨o,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨rfl,over⟩ | ⟨b,rfl,here,moved,counts⟩ := enumerated taken
  · cases ParseRun.same step
    rintro _ ⟨⟩
    refine ⟨fun i b at_ => places i b (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 over) at_,sole,fun a b c one two => ?_⟩
    have := (inverse a c).mp one
    exact Option.some.inj (this.symm.trans ((inverse b c).mp two))
  obtain ⟨⟨a,offset⟩,indexed,step⟩ := ParseRun.bind_ok.mp step
  peel step with bad asked
  obtain ⟨_,step⟩ | ⟨_,step⟩ := tested step
  · cases ParseRun.same step
    simp
  obtain ⟨⟨fine,forward1⟩,first,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨yes,step⟩ | ⟨_,step⟩ := tested step
  case' inr => cases ParseRun.same step; simp
  obtain ⟨to_,one_way⟩ := agreed exact first
  replace one_way := one_way yes
  obtain ⟨⟨fine1,reverse1⟩,second,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨yes,step⟩ | ⟨_,step⟩ := tested step
  case' inr => cases ParseRun.same step; simp
  obtain ⟨back,other_way⟩ := agreed exact second
  replace other_way := other_way yes
  cases ParseRun.same step
  have place : old.val[iter.iter.i]? = some (a,offset) := by rw [← count]; exact index_got indexed
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have length := iter.iter.slice.property
  have kept : ∀ x y, stands forward x = some y → stands forward1 x = some y := by
    intro x y found
    rw [to_]
    split
    · rename_i same
      rw [one_way y (same ▸ found)]
    · exact found
  refine ⟨by rw [moved],by rw [moved,counts,count],by rw [moved]; exact inside,?_,?_,?_⟩
  · intro x y
    rw [to_,back]
    by_cases xa : x = a <;> by_cases yb : y = b
    · simp [xa,yb]
    · subst xa
      simp only [ite_true,yb,ite_false]
      exact ⟨fun h => absurd (Option.some.inj h).symm yb,fun h => absurd (one_way y ((inverse x y).mpr h)) yb⟩
    · subst yb
      simp only [ite_true,xa,ite_false]
      exact ⟨fun h => absurd (other_way x ((inverse x y).mp h)) xa,fun h => absurd (Option.some.inj h).symm xa⟩
    · simp only [xa,yb,ite_false]
      exact inverse x y
  · intro i c before at_
    rw [moved] at before
    obtain earlier | rfl := Nat.lt_succ_iff_lt_or_eq.mp before
    · obtain ⟨x,at_old,found⟩ := places i c earlier at_
      exact ⟨x,at_old,kept _ _ found⟩
    · cases here.symm.trans at_
      exact ⟨_,place,by rw [to_]; simp⟩
  · intro x y found
    rw [to_] at found
    split at found
    · rename_i same
      cases found
      exact ⟨_,offset,same ▸ place,here⟩
    · exact sole x y found

theorem renamed_known (exact : Exact eq) {names : HashMap K K} {key o}
    (run : manifest.renamed copy eq hash names key = ok o) : o = (stands names key).filter (· ≠ key) := by
  unfold manifest.renamed at run
  peel run with found looked
  cases ParseRun.same ((get exact names key).symm.trans looked)
  cases found : stands names key with
  | none =>
    rw [found] at run
    simpa [core.option.Option.copied] using run.symm
  | some new =>
    rw [found] at run
    peel run with same compared
    cases ParseRun.same ((exact new key).symm.trans compared)
    by_cases same : new = key
    · have : o = none := by simpa [same] using run.symm
      simp [this,same,Option.filter]
    · have : o = some new := by simpa [same,core.option.Option.copied] using run.symm
      simp [this,same,Option.filter]

end pairs
/-! ### Paths -/

variable {σ : Type} [Foreign σ] [Calls σ]

theorem names_exact : Exact (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq) := by
  intro a b
  change ok _ = ok _
  congr

/-- An input under its new name, if it has one. Its record is still found by the old one. -/
structure Moved (names : HashMap Str Str) (before after : FileCheck) : Prop where
  path : before.path = before.cache_path → after.path = move names before.cache_path
  renamed : before.renamed = false → (after.renamed = true ↔ move names before.cache_path ≠ before.cache_path)
  disk : before.disk_path = .Borrowed before.path → after.disk_path = .Borrowed after.path
  rest : after = { before with path := after.path, renamed := after.renamed, disk_path := after.disk_path }

theorem moved_known {files moved} {names : HashMap Str Str} (run : manifest.moved files names = ok moved) :
    List.Forall₂ (Moved names) files.val moved.val := by
  unfold manifest.moved at run
  peel run with iter into
  cases ParseRun.same into
  peel run with m mapped
  cases ParseRun.same mapped
  obtain ⟨_,into,run⟩ := ParseRun.bind_ok.mp run
  cases ParseRun.same into
  obtain ⟨list,gathered,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨ys,made,whole⟩ := collected
    (fn := manifest.moved.closure.Insts.CoreOpsFunctionFnMutTupleFileCheckFileCheck)
    (fun h => by
      obtain ⟨o,_,h⟩ := ParseRun.bind_ok.mp h
      cases o <;> (cases ParseRun.same h; rfl)) (Iterator.Yields.ofVec files) gathered
  rw [List.reverse_nil,List.nil_append] at whole
  split at run
  case' isFalse => simp at run
  rw [← ParseRun.same run,alloc.vec.Vec.from_val,whole]
  refine made.imp fun before after called => ?_
  obtain ⟨o,asked,called⟩ := ParseRun.bind_ok.mp called
  have known := renamed_known names_exact asked
  cases found : stands names before.cache_path with
  | none =>
    obtain rfl : o = none := by simpa [found] using known
    cases ParseRun.same called
    exact ⟨fun h => by simp [move,found,h],fun h => by simp [move,found,h],id,rfl⟩
  | some new =>
    by_cases same : new = before.cache_path
    · obtain rfl : o = none := by simpa [found,same,Option.filter] using known
      cases ParseRun.same called
      exact ⟨fun h => by simp [move,found,h,same],fun h => by simp [move,found,h,same],id,rfl⟩
    · obtain rfl : o = some new := by simpa [found,same,Option.filter] using known
      cases ParseRun.same called
      exact ⟨fun h => by simp [move,found],fun h => by simp [move,found,same],fun _ => rfl,rfl⟩

/-- A plan has an input under its old and its new name. The checks of names read this list. -/
def Listed (plan : bald_fast_relink_plan.CacheRenamePlan) (old new : Str) : Prop :=
  ∃ pair ∈ plan.renamed.val, Str.Insts.AllocBorrowToOwnedString.to_owned old = ok pair.1 ∧
    Str.Insts.AllocBorrowToOwnedString.to_owned new = ok pair.2

theorem direct_known {old : Slice (Str × Std.Usize)} {new : Slice Str} {plan out}
    (run : manifest.rename_direct old new plan = ok out) : ∀ (i : Nat) a o b, old.val[i]? = some (a,o) →
      new.val[i]? = some b → a ≠ b → Listed out a b := by
  unfold manifest.rename_direct at run
  peel run with i sliced
  cases ParseRun.same sliced
  peel run with iter counted
  cases ParseRun.same counted
  unfold manifest.rename_direct_loop at run
  refine PartialLoop.returns (fun (iter,plan) => iter.iter.slice = new ∧ iter.count.val = iter.iter.i ∧
      ∀ (i : Nat) a o b, i < iter.iter.i → old.val[i]? = some (a,o) → new.val[i]? = some b → a ≠ b → Listed plan a b)
    (fun out => ∀ (i : Nat) a o b, old.val[i]? = some (a,o) → new.val[i]? = some b → a ≠ b → Listed out a b) ?_
    ⟨rfl,rfl,by simp⟩ run
  rintro ⟨iter,plan⟩ r ⟨rfl,count,known⟩ step
  unfold manifest.rename_direct_loop.body at step
  obtain ⟨⟨o,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨rfl,over⟩ | ⟨b,rfl,here,moved,counts⟩ := enumerated taken
  · cases ParseRun.same step
    exact fun i a o b first at_ => known i a o b (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 over) first at_
  obtain ⟨⟨a,offset⟩,indexed,step⟩ := ParseRun.bind_ok.mp step
  have place := index_got indexed
  rw [count] at place
  peel step with same compared
  have compared : same = decide (a = b) := (ParseRun.same ((names_exact a b).symm.trans compared)).symm
  have more {plan1} (kept : ∀ x y, Listed plan x y → Listed plan1 x y) (new_ : a ≠ b → Listed plan1 a b) :
      iter1.iter.slice = iter.iter.slice ∧ iter1.count.val = iter1.iter.i ∧ ∀ (i : Nat) x o y, i < iter1.iter.i →
        old.val[i]? = some (x,o) → iter.iter.slice.val[i]? = some y → x ≠ y → Listed plan1 x y := by
    refine ⟨by rw [moved],by rw [moved,counts,count],fun i x o y before one two apart => ?_⟩
    rw [moved] at before
    obtain earlier | rfl := Nat.lt_succ_iff_lt_or_eq.mp before
    · exact kept _ _ (known i x o y earlier one two apart)
    · cases here.symm.trans two
      cases place.symm.trans one
      exact new_ apart
  obtain ⟨yes,step⟩ | ⟨_,step⟩ := tested step
  · cases ParseRun.same step
    exact more (fun _ _ => id) fun apart => absurd (by simpa [yes] using compared) apart
  peel step with s1 owned
  peel step with v wrote
  peel step with s2 owned1
  peel step with v1 pushed
  cases ParseRun.same step
  have grown := PartialLoop.pushed _ pushed
  refine more ?_ fun _ => ⟨(s2,s1),by simp [grown],owned1,owned⟩
  rintro x y ⟨pair,mem,both⟩
  exact ⟨pair,by simp [grown,mem],both⟩

theorem note_known {loaded check plan out} (run : manifest.rename_note loaded check plan = ok (some out)) :
    out.renamed = plan.renamed := by
  unfold manifest.rename_note at run
  peel run with s owned
  peel run with v wrote
  peel run with s1 bytes
  peel run with o found
  cases o with
  | none =>
    cases ParseRun.same run
    rfl
  | some entry =>
    dsimp only at run
    peel run with i length
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · simp at run
    peel run with v1 wrote1
    peel run with s2 bytes1
    peel run with o1 checked
    pick run with key is
    peel run with v2 kept
    cases ParseRun.same run
    rfl

/-- The plan lists every input of the command that has a new name. -/
theorem records_known {loaded files} {old : Slice (Str × Std.Usize)} {new : Slice Str} {plan out}
    (run : manifest.rename_records loaded files old new plan = ok (some out)) : ∀ (i : Nat) a o b,
      old.val[i]? = some (a,o) → new.val[i]? = some b → a ≠ b → Listed out a b := by
  unfold manifest.rename_records at run
  peel run with plan1 direct
  peel run with none_ asked
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · simp at run
  peel run with iter into
  have all := direct_known direct
  have same : out.renamed = plan1.renamed := by
    unfold manifest.rename_records_loop at run
    refine PartialLoop.returns (fun (_,plan) => plan.renamed = plan1.renamed)
      (fun r => ∀ out, r = some out → out.renamed = plan1.renamed) ?_ rfl run out rfl
    rintro ⟨iter,plan⟩ r known step
    unfold manifest.rename_records_loop.body at step
    obtain ⟨⟨o,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
    cases o with
    | none =>
      cases ParseRun.same step
      rintro _ ⟨⟩
      exact known
    | some check =>
      dsimp only at step
      obtain ⟨_,step⟩ | ⟨_,step⟩ := tested step
      · peel step with o3 noted
        peel step with flow going
        obtain ⟨plan2,rfl,rfl⟩ | ⟨rfl,rfl⟩ := ParseRun.tried.mp going
        · cases ParseRun.same step
          exact (note_known noted).trans known
        · peel step with bad left
          cases ParseRun.same step
          cases ParseRun.same left
          simp
      · cases ParseRun.same step
        exact known
  intro i a o b one two apart
  obtain ⟨pair,mem,both⟩ := all i a o b one two apart
  exact ⟨pair,by rw [same]; exact mem,both⟩

/-- What a relink with new names has made sure of. `old` are the inputs that the cached command names,
and `new` those of the command of today. -/
structure Renaming (old : alloc.vec.Vec (Str × Std.Usize)) (new : alloc.vec.Vec Str) (names : HashMap Str Str) : Prop where
  count : old.val.length = new.val.length
  paired : Paired old.deref new.deref names

theorem rename_known {loaded files cursor count strict relaxed direct checked plan}
    (run : manifest.decode_rename loaded files cursor count strict relaxed direct = ok (some (checked,plan))) :
    ∃ old new names, manifest.decode_direct cursor count = ok (some old) ∧
      (core.ops.function.Fn.dyn Unit (alloc.vec.Vec Str)).call direct () = ok new ∧
      Renaming old new names ∧ List.Forall₂ (Moved names) files.val checked.val ∧
      ∀ path, move names path ≠ path → Listed plan path (move names path) := by
  unfold manifest.decode_rename at run
  peel run with o read
  pick run with old is
  subst is
  peel run with new asked
  obtain ⟨_,run⟩ | ⟨same,run⟩ := tested run
  · simp at run
  peel run with o1 pairing
  pick run with names is
  subst is
  peel run with moved1 moving
  peel run with a one
  peel run with b two
  peel run with o2 recorded
  pick run with plan1 is
  subst is
  cases ParseRun.same run
  have pairs : Paired old.deref new.deref names := by
    unfold manifest.paired_paths at pairing
    peel pairing with i sliced
    peel pairing with m mapped
    peel pairing with was gathered
    peel pairing with i1 sliced1
    peel pairing with m1 mapped1
    peel pairing with records gathered1
    exact paired_known names_exact pairing
  refine ⟨old,new,names,read,asked,⟨?_,pairs⟩,moved_known moving,fun path other => ?_⟩
  · have := congrArg UScalar.val (of_not_not (by simpa using same) : old.len = new.len)
    simpa using this
  · unfold move at other ⊢
    cases found : stands names path with
    | none => simp [found] at other
    | some b =>
      obtain ⟨i,o,one,two⟩ := pairs.sole path b found
      simp only [found,Option.getD_some] at other ⊢
      exact records_known recorded i path o b one two (Ne.symm other)

/-- The check of a note under the name that the new command gives its input. -/
structure Follows (names : HashMap Str Str) (root : Option std.path.Path) (note : bald_input_cache_notes.CacheNoteView)
    (check : FileCheck) : Prop where
  cached : check.cache_path = note.path
  path : check.path = move names note.path
  renamed : check.renamed = true ↔ move names note.path ≠ note.path
  size : check.size = note.size
  modified : check.mtime_ns = note.mtime_ns
  stamp : check.stamp = note.stamp
  hash : check.chash = note.content_hash
  disk : RelinkManifest.OnDisk root check.path check.disk_path

private theorem follows {names root note before moved after} (of : RelinkManifest.Read note before) (one : Moved names before moved)
    (two : RelinkManifest.Placed root moved after) : Follows names root note after := by
  have path := one.path (of.path.trans of.cached.symm)
  have renamed := one.renamed of.same
  have disk := two.disk (one.disk (of.disk.trans (by rw [of.path])))
  have a := one.rest
  have b := two.rest
  rw [of.cached] at path renamed
  rw [path] at disk
  rw [b,a]
  exact ⟨of.cached,path,renamed,of.size,of.modified,of.stamp,of.hash,by rw [← path] at disk; exact disk⟩

/-- For a command in which only names of inputs differ, every note has a check under the new name. -/
theorem renamed_decoded {loaded root direct strict relaxed m}
    (run : manifest.decode loaded root (.Rename strict relaxed) direct = ok (some m)) :
    ∃ old new names region decoded notes rest,
      (core.ops.function.Fn.dyn Unit (alloc.vec.Vec Str)).call direct () = ok new ∧ Renaming old new names ∧
      bald_input_cache_format.Loaded.Insts.CoreOpsDerefDerefNotesRegion.deref loaded = ok region ∧
      bald_input_cache_notes.NotesRegion.decode_notes region = ok (some decoded) ∧
      RelinkManifest.Notes decoded.cursor notes rest ∧ notes.length = decoded.counts.notes.val ∧
      List.Forall₂ (Follows names root) notes m.files.val ∧
      ∃ plan, m.rename = some plan ∧ ∀ path, move names path ≠ path → Listed plan path (move names path) := by
  unfold manifest.decode at run
  peel run with region entered
  peel run with o found
  pick run with decoded is
  subst is
  peel run with o1 read
  pick run with pair is
  subst is
  obtain ⟨files,cursor⟩ := pair
  peel run with o2 missed
  pick run with pair is
  subst is
  obtain ⟨absent,cursor1⟩ := pair
  peel run with o3 following
  pick run with pair is
  subst is
  obtain ⟨files1,plan⟩ := pair
  obtain ⟨⟨o4,writes⟩,lists,run⟩ := ParseRun.bind_ok.mp run
  pick run with misses is
  subst is
  peel run with misses1 missing
  obtain ⟨notes,past,count,checks⟩ := RelinkManifest.files_known read
  obtain ⟨old,new,names,_,asked,renamed,moves,listed⟩ := rename_known following
  have finish {placed} (put : List.Forall₂ (RelinkManifest.Placed root) files1.val placed) : List.Forall₂ (Follows names root) notes placed :=
    joined (joined checks moves fun _ _ _ a b => (⟨_,a,b⟩ : ∃ x, RelinkManifest.Read _ x ∧ Moved names x _))
      put fun _ _ _ ⟨_,a,b⟩ c => follows a b c
  let next (files : alloc.vec.Vec FileCheck) : Option InputManifest :=
    some ⟨files,misses1,absent.warnings,some { plan with writes },absent.null_only⟩
  refine ⟨old,new,names,region,decoded,notes,cursor,asked,renamed,entered,found,past,count,?_⟩
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · peel run with warned looked
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · simp at run
    obtain ⟨placed,put,whole⟩ := RelinkManifest.placed_known (next := next) run
    cases whole
    exact ⟨finish put,_,rfl,listed⟩
  · obtain ⟨placed,put,whole⟩ := RelinkManifest.placed_known (next := next) run
    cases whole
    exact ⟨finish put,_,rfl,listed⟩

#print axioms paired_known
#print axioms records_known
#print axioms rename_known
#print axioms renamed_decoded
end RelinkRename
end bald_fast_relink_cache
