import MachoLibraryStage
import MachoDylibCases

/-! The hypotheses of `libraries_right` and `places_right` hold together: a link without libraries goes through all steps. -/
open Aeneas Aeneas.Std Result
open bald_macho_dylib_plan MachoDylibCases MachoLibraryStage MachoDylibCombine
open IteratorStream (Reads)
namespace MachoDylibExample
set_option linter.unusedSimpArgs false

theorem merges : Merges := by
  intro a b r run
  unfold bald_macho_dylib_merge.merge at run
  obtain rfl := LoopInverse.got (show ok a = ok r from run)
  exact ⟨rfl,rfl,rfl,rfl⟩

def table : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal := ⟨vec [],vec []⟩
def none_ : bald_macho_name_map.NameSet := ⟨vec [],0#usize⟩

theorem empty_ {α : Type} (h : (0:Nat) ≤ 100) : (vec [] h : alloc.vec.Vec α).val = [] ∧ (few [] h : Slice α).val = [] := ⟨by simp [vec],by simp [few]⟩

theorem combined : ∃ c, combine (vec []) (few []) false = ok c ∧ c.canonical = none ∧ c.dylibs.val = [] ∧ c.uses.val = [] := by
  unfold combine combine_loop0 combine_loop1
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  rw [loop.eq_def]
  simp only [combine_loop0.body,core.slice.iter.IteratorSliceIter.next]
  rw [dite_eq_right (by simp [few])]
  simp only [bind_ok,uncurry,core.bool.Bool.then,Bool.false_eq_true,ite_false,std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default]
  rw [loop.eq_def]
  simp only [combine_loop1.body]
  rw [ite_eq_right (by change ¬ (0 < (alloc.vec.Vec.len (vec [])).val); simp [vec])]
  simp only [bind_ok,uncurry,alloc.vec.Vec.truncate]
  refine ⟨_,rfl,rfl,?_,?_⟩
  · simp [vec]
  · simp [alloc.vec.Vec.with_capacity]

theorem steps {T0 J : Type} (given : core.iter.traits.collect.IntoIterator T0 bald_macho_names.NameId J) {imports : T0} {start} (into : given.into_iter imports = ok start)
    (over : given.iteratorInst.next start = ok (none,start)) :
    ∃ places d3 u3, Steps (vec []) (few []) imports given table none_ (few []) none_ () false places d3 u3 ∧ places.val = [] ∧ d3.val = [] ∧ u3.val = [] := by
  obtain ⟨c,run,plain,cd,cu⟩ := combined
  have count : alloc.vec.Vec.len c.dylibs = 0#usize := UScalar.eq_of_val_eq (by simp [cd])
  have made {α : Type} (k : core.clone.Clone α) (x : α) (same : k.clone x = ok x) : ∃ v, alloc.vec.from_elem_global k x 0#usize = ok v ∧ v.val = [] := by
    obtain ⟨v,run,are,_⟩ := Straight.result (alloc.vec.from_elem_global_spec k x 0#usize same)
    exact ⟨v,run,by rw [are]; rfl⟩
  have idle : ∃ i, unused given (alloc.vec.Vec.len c.dylibs) imports table = ok i := by
    obtain ⟨v,v1,_⟩ := made core.clone.CloneBool false rfl
    unfold unused unused_loop0 unused_loop1
    simp only [count,v1,into,bind_ok]
    rw [loop.eq_def]
    simp only [unused_loop0.body,over,bind_ok,uncurry]
    rw [loop.eq_def]
    simp only [unused_loop1.body]
    rw [ite_eq_right (by decide)]
    exact ⟨_,bind_ok ..⟩
  obtain ⟨idle_,idle⟩ := idle
  have weaker : weaken_optional given (alloc.vec.Vec.deref c.uses) imports table none_ = ok (alloc.vec.Vec.deref c.uses) := by
    have len : Slice.len (alloc.vec.Vec.deref c.uses) = 0#usize := UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.deref,cu])
    obtain ⟨v,v1,_⟩ := made (core.clone.CloneTuple2 core.clone.CloneBool core.clone.CloneBool) (false,false) (by simp [core.clone.CloneTuple2,core.clone.CloneBool,core.clone.CloneTuple2.clone])
    unfold weaken_optional weaken_optional_loop0 weaken_optional_loop1
    simp only [len,v1,into,bind_ok]
    rw [loop.eq_def]
    simp only [weaken_optional_loop0.body,over,bind_ok,uncurry]
    rw [loop.eq_def]
    simp only [weaken_optional_loop1.body,len]
    rw [ite_eq_right (by decide)]
    simp only [bind_ok]
  have older : fulfil (few []) none_ table () (alloc.vec.Vec.deref c.uses) = ok (alloc.vec.Vec.deref c.uses) := by
    unfold fulfil fulfil_loop
    rw [loop.eq_def]
    simp only [fulfil_loop.body]
    rw [ite_eq_right (by change ¬ (0 < (Slice.len (few [])).val); simp [few])]
    simp only [bind_ok]
  have gone : ∃ g, leaving (alloc.vec.Vec.deref idle_) false (alloc.vec.Vec.deref c.dylibs) (alloc.vec.Vec.deref c.uses) = ok g ∧ g.val = [] := by
    unfold leaving leaving_loop
    simp only []
    rw [loop.eq_def]
    simp only [leaving_loop.body]
    rw [ite_eq_right (by change ¬ (_ < (Slice.len (alloc.vec.Vec.deref c.dylibs)).val); simp [alloc.vec.Vec.deref,cd])]
    exact ⟨_,bind_ok ..,by simp [alloc.vec.Vec.with_capacity]⟩
  obtain ⟨g,gone,g_⟩ := gone
  have len : Slice.len (alloc.vec.Vec.deref g) = 0#usize := UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.deref,g_])
  have numbers : ∃ p, renumber (alloc.vec.Vec.deref g) = ok p ∧ p.val = [] := by
    unfold renumber renumber_loop
    simp only [len]
    rw [loop.eq_def]
    simp only [renumber_loop.body,len]
    rw [ite_eq_right (by change ¬ (_ < 0); omega)]
    exact ⟨_,bind_ok ..,by simp [alloc.vec.Vec.with_capacity]⟩
  obtain ⟨places,numbers,p_⟩ := numbers
  have kept {α : Type} (v : alloc.vec.Vec α) (v_ : v.val = []) : ∃ w, keep v (alloc.vec.Vec.deref g) = ok w ∧ w.val = [] := by
    unfold keep keep_loop
    rw [loop.eq_def]
    simp only [keep_loop.body]
    rw [ite_eq_right (by change ¬ (0 < (alloc.vec.Vec.len v).val); simp [v_])]
    simp only [bind_ok,uncurry,alloc.vec.Vec.truncate]
    exact ⟨_,rfl,by simp [v_]⟩
  have left_ : ∃ w d u, remove c.dylibs ⟨alloc.vec.Vec.deref c.uses⟩ (alloc.vec.Vec.deref g) = ok (w,d,u) ∧ d.val = [] ∧ u.val = [] := by
    obtain ⟨d,d1,d2⟩ := kept c.dylibs cd
    obtain ⟨u,u1,u2⟩ := kept (⟨alloc.vec.Vec.deref c.uses⟩ : alloc.vec.Vec bald_macho_core.DylibUse) (by show (alloc.vec.Vec.deref c.uses).val = []; rw [whole,cu])
    unfold remove remove_loop
    rw [loop.eq_def]
    simp only [remove_loop.body]
    rw [ite_eq_right (by change ¬ (0 < (alloc.vec.Vec.len c.dylibs).val); simp [cd])]
    simp only [bind_ok,uncurry,d1,u1]
    exact ⟨_,_,_,rfl,d2,u2⟩
  obtain ⟨w,d,u,left_,d_,u_⟩ := left_
  exact ⟨places,d,u,⟨false,c,run,_,by rw [plain],idle_,idle,_,weaker,_,older,g,gone,numbers,w,left_⟩,p_,d_,u_⟩

theorem source_ : ∃ start, given.into_iter (vec []) = ok start ∧ given.iteratorInst.next start = ok (none,start) := by
  refine ⟨_,rfl,?_⟩
  show alloc.vec.into_iter.IteratorIntoIter.next (vec [] : alloc.vec.Vec bald_macho_names.NameId) = _
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i h
    have : (vec [] : alloc.vec.Vec bald_macho_names.NameId).val = [] := by simp [vec]
    rw [this] at h
    cases h

/-- A link and an image without libraries. -/
def link : MachoLink.Meaning.Link := { (default : MachoLink.Meaning.Link) with job := { (default : MachoLink.Job) with linked := #[], options := {} } }
def seen : MachoLink.Meaning.Seen := MachoLink.Meaning.seen .empty { (default : MachoLink.View) with dependencies := #[] } default

theorem none_asked : MachoLink.Libraries.spread (requests (vec [] : alloc.vec.Vec bald_macho_dylib.MachoDylib).val (few [] : Slice bald_macho_core.DylibUse).val) = [] := by
  simp [vec,few]
  rfl

theorem homes : Homes ([] : List bald_macho_names.NameId) (few [] : Slice bald_macho_types.PreviousDylib).val none_
    (MachoLink.Libraries.spread (requests (vec [] : alloc.vec.Vec bald_macho_dylib.MachoDylib).val (few [] : Slice bald_macho_core.DylibUse).val)).length where
  imported n h := by
    have : bald_macho_name_map.NameSet.contains none_ n = ok false := by
      unfold bald_macho_name_map.NameSet.contains
      obtain ⟨q,div,_⟩ := UScalar.div_spec (UScalar.cast .Usize n : Std.Usize) (y := 64#usize) (by decide)
      simp only [bald_macho_names.NameId.index,bind_ok,div]
      have : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64) (alloc.vec.Vec.deref none_.words) q = ok none := by
        change ok ((alloc.vec.Vec.deref none_.words).val[q.val]?) = _
        rw [show (alloc.vec.Vec.deref none_.words).val = [] by simp [alloc.vec.Vec.deref,none_,vec]]
        rfl
      rw [this,bind_ok]; rfl
    rw [this] at h
    simp at h
  inside := by simp [few]
  few := by rw [none_asked]; decide

theorem right : link.Libraries seen ∧ ∀ k n : Nat, (none : Option Nat) = some n → ∃ (y : MachoLink.Linked) (d : MachoLink.Dependency), link.job.linked[k]? = some y ∧
    seen.view.dependencies[n]? = some d ∧ d.installName = y.library.installName := by
  obtain ⟨start,into,over⟩ := source_
  obtain ⟨places,d3,u3,s,p_,d_,u_⟩ := steps given into over
  refine ⟨libraries_right merges into (.nil over) (l := link) (x := seen) s homes ?_ ?_ ?_ ?_,
    places_right merges into (.nil over) (l := link) (x := seen) s homes (by rw [d_]; rfl) (library := fun _ => none) (fun _ _ h => nomatch h)⟩
  · rw [none_asked]
    exact ⟨by simp,by simp [link],by simp [link],by simp⟩
  · rw [d_]; rfl
  · simp [few]
  · intro count gone _
    rw [none_asked]
    exact ⟨by simp [MachoLink.Libraries.stays],by simp⟩

#print axioms right
end MachoDylibExample
