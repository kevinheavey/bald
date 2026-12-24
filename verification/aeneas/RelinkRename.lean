import RelinkManifest

/-! Inputs with new names. A relink pairs the old command's inputs with the new ones by their places. It
goes ahead sole if no name stands for two, and then checks each input under its new name. -/
open Aeneas Aeneas.Std Result ParseRun
open core.iter.traits.iterator
open std.collections.hash.map (HashMap)
namespace bald_fast_relink_cache
open bald_fast_relink_plan.input (FileCheck InputManifest)
namespace RelinkRename

/-- A comparison is the equality of Lean. -/
def Exact {K : Type} [DecidableEq K] (eq : core.cmp.Eq K) : Prop :=
  ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b))

/-- What a name stands for. -/
def target {K V : Type} [DecidableEq K] (names : HashMap K V) (key : K) : Option V :=
  (names.entries.find? fun entry => decide (key = entry.1)).map (·.2)

/-- Where an input is now. -/
def move {K : Type} [DecidableEq K] (names : HashMap K K) (key : K) : K := (target names key).getD key

section pairs
variable {K G : Type} [DecidableEq K] {copy : core.marker.Copy K} {eq : core.cmp.Eq K} {hash : core.hash.Hash K}

theorem get {V : Type} (exact : Exact eq) (names : HashMap K V) (key : K) :
    names.get (core.borrow.Borrow.Blanket K) eq key = ok (target names key) :=
  HashMap.get.spec _ eq names key id (fun _ _ => rfl) (exact key)

theorem inserted {V : Type} {names next : HashMap K V} {key value old} {H : Type}
    {build : core.hash.BuildHasher rustc_hash.FxBuildHasher H}
    (run : std.collections.hash.map.HashMap.insert (S := rustc_hash.FxBuildHasher) eq hash build names key value = ok (old,next)) (other : K) :
    target next other = if other = key then some value else target names other := by
  obtain ⟨_,_,run⟩ := ParseRun.bind_ok.mp run
  cases ParseRun.same run
  by_cases same : other = key <;> simp [target,same]

variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
theorem index_got {T : Type} {s : Slice T} {i : Std.Usize} {x} (run : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  unfold Slice.index_usize at run
  split at run
  · simp at run
  · rename_i y eq
    have : y = x := by simpa using run
    simpa [this] using eq

private theorem agreed (exact : Exact eq) {names : HashMap K K} {key other}
    (run : manifest.agrees copy eq hash names key other = ok true) : ∀ seen, target names key = some seen → seen = other := by
  unfold manifest.agrees at run
  peel run with o looked
  cases ParseRun.same ((get exact names key).symm.trans looked)
  intro seen found
  rw [found] at run
  have := (exact seen other).symm.trans run
  simpa using this

theorem enumerated {T : Type} {iter next : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)} {o}
    (run : core.iter.adapters.enumerate.IteratorEnumerate.next (IteratorSliceIter T) iter = ok (o,next)) :
    (o = none ∧ iter.iter.slice.val.length ≤ iter.iter.i) ∨ ∃ x, o = some (iter.count,x) ∧
      iter.iter.slice.val[iter.iter.i]? = some x ∧ next.iter = ⟨iter.iter.slice,iter.iter.i+1⟩ ∧
      next.count.val = iter.count.val + 1 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at run
  obtain ⟨⟨x,rest⟩,took,run⟩ := ParseRun.bind_ok.mp run
  replace took : core.slice.iter.IteratorSliceIter.next iter.iter = ok (x,rest) := took
  unfold core.slice.iter.IteratorSliceIter.next at took
  split at took
  · rename_i inside
    cases ParseRun.same took
    peel run with count more
    cases ParseRun.same run
    refine .inr ⟨_,rfl,?_,rfl,by simpa using ParseRun.plus more⟩
    simp at inside ⊢
    rw [List.getElem?_eq_getElem inside]
    rfl
  · rename_i outside
    cases ParseRun.same took
    cases ParseRun.same run
    exact .inl ⟨rfl,by simpa using outside⟩

/-- The two tables are each other's inverse. -/
def Inverse (forward reverse : HashMap K K) : Prop := ∀ a b, target forward a = some b ↔ target reverse b = some a

structure Paired (old : Slice (K × Std.Usize)) (new : Slice K) (names : HashMap K K) : Prop where
  /-- Each name of the old command stands for the one in its place. -/
  places : ∀ (i : Nat) b, new.val[i]? = some b → ∃ a, old.val[i]? = some a ∧ target names a.1 = some b
  /-- Nothing else has a new name. -/
  sole : ∀ a b, target names a = some b → ∃ (i : Nat) (o : Std.Usize), old.val[i]? = some (a,o) ∧ new.val[i]? = some b
  /-- No name stands for two. -/
  apart : ∀ a b c, target names a = some c → target names b = some c → a = b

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
      (∀ (i : Nat) b, i < iter.iter.i → new.val[i]? = some b → ∃ a, old.val[i]? = some a ∧ target forward a.1 = some b) ∧
      ∀ a b, target forward a = some b → ∃ (i : Nat) (o : Std.Usize), old.val[i]? = some (a,o) ∧ new.val[i]? = some b)
    (fun r => ∀ names, r = some names → Paired old new names) ?_
    ⟨rfl,rfl,by simp,by intro a b; simp [target],by simp,by simp [target]⟩ run names rfl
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
  peel step with fine first
  obtain ⟨yes,step⟩ | ⟨_,step⟩ := tested step
  case' inr => cases ParseRun.same step; simp
  subst yes
  peel step with fine second
  obtain ⟨yes,step⟩ | ⟨_,step⟩ := tested step
  case' inr => cases ParseRun.same step; simp
  subst yes
  obtain ⟨⟨_,forward1⟩,putting,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨⟨_,reverse1⟩,putting1,step⟩ := ParseRun.bind_ok.mp step
  cases ParseRun.same step
  have to_ := inserted putting
  have back := inserted putting1
  have one_way := agreed exact first
  have other_way := agreed exact second
  have place : old.val[iter.iter.i]? = some (a,offset) := by rw [← count]; exact index_got indexed
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have length := iter.iter.slice.property
  have kept : ∀ x y, target forward x = some y → target forward1 x = some y := by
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
    (run : manifest.renamed copy eq hash names key = ok o) : o = (target names key).filter (· ≠ key) := by
  unfold manifest.renamed at run
  peel run with found looked
  cases ParseRun.same ((get exact names key).symm.trans looked)
  cases found : target names key with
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
  rest : after = { before with path := after.path, renamed := after.renamed }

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
  obtain ⟨ys,made,whole⟩ := RelinkManifest.collected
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
  cases found : target names before.cache_path with
  | none =>
    obtain rfl : o = none := by simpa [found] using known
    cases ParseRun.same called
    exact ⟨fun h => by simp [move,found,h],fun h => by simp [move,found,h],rfl⟩
  | some new =>
    by_cases same : new = before.cache_path
    · obtain rfl : o = none := by simpa [found,same,Option.filter] using known
      cases ParseRun.same called
      exact ⟨fun h => by simp [move,found,h,same],fun h => by simp [move,found,h,same],rfl⟩
    · obtain rfl : o = some new := by simpa [found,same,Option.filter] using known
      cases ParseRun.same called
      exact ⟨fun h => by simp [move,found],fun h => by simp [move,found,same],rfl⟩

/-- What a relink with new names has made sure of. `old` are the inputs that the cached command names,
and `new` those of the command of today. -/
structure Renaming (old : alloc.vec.Vec (Str × Std.Usize)) (new : alloc.vec.Vec Str) (names : HashMap Str Str) : Prop where
  count : old.val.length = new.val.length
  paired : Paired old.deref new.deref names

theorem rename_known {loaded files cursor count strict relaxed direct checked plan}
    (run : manifest.decode_rename loaded files cursor count strict relaxed direct = ok (some (checked,plan))) :
    ∃ old new names, manifest.decode_direct cursor count = ok (some old) ∧
      (core.ops.function.Fn.dyn Unit (alloc.vec.Vec Str)).call direct () = ok new ∧
      Renaming old new names ∧ List.Forall₂ (Moved names) files.val checked.val := by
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
  cases ParseRun.same run
  refine ⟨old,new,names,read,asked,⟨?_,?_⟩,moved_known moving⟩
  · have := congrArg UScalar.val (of_not_not (by simpa using same) : old.len = new.len)
    simpa using this
  · unfold manifest.paired_paths at pairing
    peel pairing with i sliced
    peel pairing with m mapped
    peel pairing with was gathered
    peel pairing with i1 sliced1
    peel pairing with m1 mapped1
    peel pairing with records gathered1
    exact paired_known names_exact pairing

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
  disk : manifest.disk_path root check.path = ok check.disk_path

private theorem follows {names root note before moved after} (of : RelinkManifest.Of note before) (one : Moved names before moved)
    (two : RelinkManifest.Placed root moved after) : Follows names root note after := by
  have path := one.path (of.path.trans of.cached.symm)
  have renamed := one.renamed of.same
  have disk := two.disk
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
      List.Forall₂ (Follows names root) notes m.files.val := by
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
  peel run with o4 lists
  pick run with pair is
  subst is
  obtain ⟨misses,plan1⟩ := pair
  peel run with misses1 missing
  obtain ⟨notes,past,count,checks⟩ := RelinkManifest.files_known read
  obtain ⟨old,new,names,_,asked,renamed,moves⟩ := rename_known following
  have finish {placed} (put : manifest.files_on_disk root files1 = ok placed) : List.Forall₂ (Follows names root) notes placed.val :=
    RelinkManifest.joined (RelinkManifest.joined checks moves fun _ _ _ a b => (⟨_,a,b⟩ : ∃ x, RelinkManifest.Of _ x ∧ Moved names x _))
      (RelinkManifest.disk_known put) fun _ _ _ ⟨_,a,b⟩ c => follows a b c
  refine ⟨old,new,names,region,decoded,notes,cursor,asked,renamed,entered,found,past,count,?_⟩
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · peel run with warned looked
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · simp at run
    peel run with placed put
    cases ParseRun.same run
    exact finish put
  · peel run with placed put
    cases ParseRun.same run
    exact finish put

#print axioms paired_known
#print axioms rename_known
#print axioms renamed_decoded
end RelinkRename
end bald_fast_relink_cache
