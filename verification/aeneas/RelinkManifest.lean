import FastRelinkCache
import ParseRun
import PartialLoop

/-! The inputs that a relink checks are those that the cache lists, one check for each note. -/
open Aeneas Aeneas.Std Result ParseRun
open core.iter.traits.iterator
namespace bald_fast_relink_cache
open bald_fast_relink_plan.input (FileCheck InputManifest)
open bald_input_cache_notes (CacheNoteView CacheNotesCursor)
namespace RelinkManifest
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Reading these notes one after the other leads from one place in the cache to another. -/
inductive Notes : CacheNotesCursor → List CacheNoteView → CacheNotesCursor → Prop where
  | nil {c} : Notes c [] c
  | snoc {a b c notes note} (before : Notes a notes b) (next : CacheNotesCursor.next_note b = ok (some note,c)) :
      Notes a (notes ++ [note]) c

/-- The check of a note, before the names of a changed command are applied. -/
structure Of (note : CacheNoteView) (check : FileCheck) : Prop where
  cached : check.cache_path = note.path
  path : check.path = note.path
  same : check.renamed = false
  size : check.size = note.size
  modified : check.mtime_ns = note.mtime_ns
  stamp : check.stamp = note.stamp
  hash : check.chash = note.content_hash

theorem check_known {note check} (run : manifest.file_check note = ok (some check)) : Of note check := by
  unfold manifest.file_check at run
  peel run with r made
  peel run with o turned
  pick run with fields is
  cases ParseRun.same run
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

omit [Foreign σ] [Calls σ] in
private theorem range_next {iter next : core.ops.range.Range Std.Usize} {o}
    (run : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o,next)) :
    (o = none ∧ iter.«end».val ≤ iter.start.val) ∨
    ((∃ i, o = some i) ∧ iter.start.val < iter.«end».val ∧ next.«end» = iter.«end» ∧ next.start.val = iter.start.val + 1) := by
  by_cases lt : iter.start.val < iter.«end».val
  · have small : iter.start.val < UScalar.max .Usize := by
      have := UScalar.hmax iter.«end»
      rw [UScalar.max]
      omega
    simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
      core.iter.range.UScalarStep.forward_checked,lt,small] at run
    obtain ⟨rfl,rfl⟩ := run
    exact .inr ⟨⟨_,rfl⟩,lt,rfl,rfl⟩
  · simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,lt] at run
    exact .inl ⟨run.1.symm,by omega⟩

/-- One check for each of the first `count` notes. -/
theorem files_known {cursor count files rest} (run : manifest.decode_files cursor count = ok (some (files,rest))) :
    ∃ notes, Notes cursor notes rest ∧ notes.length = count.val ∧ List.Forall₂ Of notes files.val := by
  unfold manifest.decode_files manifest.repeated manifest.repeated_loop at run
  refine PartialLoop.returns (fun (iter,files,rest) => ∃ notes, Notes cursor notes rest ∧ iter.«end» = count ∧
      iter.start.val ≤ count.val ∧ notes.length = iter.start.val ∧ List.Forall₂ Of notes files.val)
    (fun r => ∀ files rest, r = some (files,rest) → ∃ notes, Notes cursor notes rest ∧ notes.length = count.val ∧
      List.Forall₂ Of notes files.val) ?_ ⟨[],.nil,rfl,by simp,by simp,by simp [alloc.vec.Vec.with_capacity]⟩ run files rest rfl
  rintro ⟨iter,files,rest⟩ r ⟨notes,past,stop,fits,length,checks⟩ step
  unfold manifest.repeated_loop.body at step
  obtain ⟨⟨o,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨rfl,over⟩ | ⟨⟨i,rfl⟩,inside,same,moved⟩ := range_next taken
  · cases ParseRun.same step
    rintro _ _ ⟨⟩
    exact ⟨notes,past,by rw [length]; rw [stop] at over; omega,checks⟩
  peel step with o1 called
  obtain ⟨⟨note,next⟩,read,called⟩ := ParseRun.bind_ok.mp called
  peel step with flow going
  obtain ⟨⟨files1,rest1⟩,rfl,rfl⟩ | ⟨rfl,rfl⟩ := ParseRun.tried.mp going
  case' inr =>
    peel step with bad left
    cases ParseRun.same step
    cases ParseRun.same left
    simp
  cases ParseRun.same step
  pick called with view is
  subst is
  peel called with checked checking
  pick called with check is
  subst is
  peel called with grown pushed
  cases ParseRun.same called
  have grown := PartialLoop.pushed _ pushed
  refine ⟨notes ++ [view],.snoc past read,same.trans stop,by rw [moved]; rw [stop] at inside; omega,by simp [length,moved],?_⟩
  rw [grown]
  exact List.rel_append checks (.cons (check_known checking) .nil)

/-- A collected map has one answer for each item. -/
private theorem collected {I T U F : Type} {it : Iterator I T} {fn : core.ops.function.FnMut F T U} {f : F}
    (still : ∀ {x o f'}, fn.call_mut f x = ok (o,f') → f' = f) {i xs} (all : it.Yields i xs) :
    ∀ {acc out}, alloc.vec.FromIteratorVec.iterToList (IteratorMap it fn) ⟨i,f⟩ acc = ok out →
      ∃ ys, List.Forall₂ (fun x y => fn.call_mut f x = ok (y,f)) xs ys ∧ out = acc.reverse ++ ys := by
  induction all with
  | nil stop =>
    intro acc out run
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    simp only [core.iter.adapters.map.Map.next,stop] at run
    exact ⟨[],.nil,by simpa using run.symm⟩
  | @cons i j x xs step _ ih =>
    intro acc out run
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    simp only [core.iter.adapters.map.Map.next,step] at run
    obtain ⟨⟨o,state⟩,next,run⟩ := ParseRun.bind_ok.mp run
    obtain ⟨_,first,next⟩ := ParseRun.bind_ok.mp next
    cases ParseRun.same first
    obtain ⟨⟨y,f'⟩,called,next⟩ := ParseRun.bind_ok.mp next
    cases ParseRun.same next
    cases still called
    obtain ⟨ys,made,whole⟩ := ih run
    exact ⟨y :: ys,.cons called made,by simpa using whole⟩

/-- The file of a check is its path under the root directory of the link. Nothing else changes. -/
structure Placed (root : Option std.path.Path) (before after : FileCheck) : Prop where
  disk : manifest.disk_path root before.path = ok after.disk_path
  rest : after = { before with disk_path := after.disk_path }

theorem disk_known {root files placed} (run : manifest.files_on_disk root files = ok placed) :
    List.Forall₂ (Placed root) files.val placed.val := by
  unfold manifest.files_on_disk at run
  peel run with iter into
  cases ParseRun.same into
  peel run with m mapped
  cases ParseRun.same mapped
  obtain ⟨_,into,run⟩ := ParseRun.bind_ok.mp run
  cases ParseRun.same into
  obtain ⟨list,gathered,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨ys,made,whole⟩ := collected
    (fn := manifest.files_on_disk.closure.Insts.CoreOpsFunctionFnMutTupleFileCheckFileCheck)
    (fun h => by
      obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h
      cases ParseRun.same h
      rfl) (Iterator.Yields.ofVec files) gathered
  rw [List.reverse_nil,List.nil_append] at whole
  split at run
  case' isFalse => simp at run
  rw [← ParseRun.same run,alloc.vec.Vec.from_val,whole]
  refine made.imp fun before after called => ?_
  obtain ⟨disk,placed,called⟩ := ParseRun.bind_ok.mp called
  cases ParseRun.same called
  exact ⟨placed,rfl⟩

private theorem joined {A B C : Type} {R : A → B → Prop} {S : B → C → Prop} {T : A → C → Prop} : ∀ {xs ys zs},
    List.Forall₂ R xs ys → List.Forall₂ S ys zs → (∀ x y z, R x y → S y z → T x z) → List.Forall₂ T xs zs
  | _, _, _, .nil, .nil, _ => .nil
  | _, _, _, .cons a one, .cons b two, both => .cons (both _ _ _ a b) (joined one two both)

/-- For an unchanged command every note has a check under its own name. -/
theorem decode_known {loaded root direct m} (run : manifest.decode loaded root .Strict direct = ok (some m)) :
    m.rename = none ∧ ∃ region decoded notes rest,
      bald_input_cache_format.Loaded.Insts.CoreOpsDerefDerefNotesRegion.deref loaded = ok region ∧
      bald_input_cache_notes.NotesRegion.decode_notes region = ok (some decoded) ∧
      Notes decoded.cursor notes rest ∧ notes.length = decoded.counts.notes.val ∧
      List.Forall₂ (fun note check => Of note check ∧ manifest.disk_path root note.path = ok check.disk_path) notes m.files.val := by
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
  peel run with misses missing
  peel run with placed put
  cases ParseRun.same run
  obtain ⟨notes,past,count,checks⟩ := files_known read
  refine ⟨rfl,region,decoded,notes,cursor,entered,found,past,count,?_⟩
  refine joined checks (disk_known put) fun note before after known placed => ?_
  have same := placed.rest
  have disk := placed.disk
  rw [known.path] at disk
  rw [same]
  exact ⟨⟨known.cached,known.path,known.same,known.size,known.modified,known.stamp,known.hash⟩,disk⟩

#print axioms files_known
#print axioms decode_known
end RelinkManifest
end bald_fast_relink_cache
