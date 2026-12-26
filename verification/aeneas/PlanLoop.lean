import PartialLoop
import PlanStep

/-! **What a plan does for all sections** (`planned_sections`, the first loop of `build_patch_file`). It joins the steps of `PlanStep`, one for each
section in order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_input_cache_patch_plan bald_input_cache_patch
open bald_input_cache_patch_plan.bald_input_patch_compare (Comparison)
open PlanParts (Record Id Fresh got)
open PartialLoop (Gives)
namespace PlanLoop
variable {σ : Type} [Foreign σ]

/-- One section, with what the plan says about it and the parts that it adds. -/
structure Step where
  i : Std.Usize
  id : Id
  sec : Fresh
  windows : bald_input_patch_spans.union.WindowUnion
  check : bald_input_fingerprint.SectionCheck
  /-- Where the cache holds the section's size, if it does. -/
  field : Std.Usize
  planned : Planned
  made : List PatchSec

/-- The section's bytes are written anew. -/
def Step.patched (s : Step) : Bool := match s.planned with | .Kept | .Grown .. => true | _ => false
def Step.resized (s : Step) : Bool := match s.planned with | .Grown .. => true | _ => false
/-- Something in the section is not as the old link had it. -/
def Step.drifted (s : Step) : Bool := match s.planned with | .Nothing => false | _ => true
/-- The cache holds the section's size. -/
def Step.sized (s : Step) : Bool := match s.check with | .Hashed | .Output => true | _ => false
def Step.defers (s : Step) (k : Table) : Prop := s.planned = .Defer k
instance (s : Step) : Decidable (s.defers .Relocations) := by
  unfold Step.defers
  cases s.planned with
  | Defer k => cases k <;> first | exact .isTrue rfl | exact .isFalse (by simp)
  | _ => exact .isFalse (by simp)
def Step.tails (s : Step) : List bald_input_patch_spans.ProtectedTail := match s.planned with | .Grown t _ => t.toList | _ => []
def Step.routes (s : Step) : List bald_elf_incr_route.Change := match s.planned with | .Grown _ r => r.val | _ => []

/-- The plan is the sum of its steps. -/
structure Sums (n : Nat) (steps : List Step) (plan : Sections) : Prop where
  parts : plan.parts.val = steps.flatMap (·.made)
  drifted : plan.drifted.val = (steps.filter (·.drifted)).map (·.id)
  patched : plan.patched.val = steps.map (·.patched) ++ List.replicate (n-steps.length) false
  resized : plan.resized.val = steps.map (·.resized) ++ List.replicate (n-steps.length) false
  relocations : plan.relocations.val = (steps.filter fun s => s.defers .Relocations).map (·.i)
  symbols : plan.symbols = true ↔ ∃ s ∈ steps, s.defers .Symbols
  frames : plan.frames = true ↔ ∃ s ∈ steps, s.defers .Frames
  sizes : plan.sizes.val = (steps.filter (·.resized)).map fun s => ⟨s.field,UScalar.cast .U32 s.sec.body.len⟩
  tails : plan.protected_tails.val = steps.flatMap (·.tails)
  routes : plan.route_changes.val = steps.flatMap (·.routes)

theorem extended {T I J : Type} {into : core.iter.traits.collect.IntoIterator I T J} {v w : alloc.vec.Vec T} {extra : I} {i : J} {xs : List T}
    (init : into.into_iter extra = ok i) (yields : into.iteratorInst.Yields i xs) (run : alloc.vec.Vec.extend into v extra = ok w) :
    w.val = v.val ++ xs := by
  unfold alloc.vec.Vec.extend at run
  rw [init,bind_ok] at run
  refine PartialLoop.returns (fun s => ∃ rest, into.iteratorInst.Yields s.2 rest ∧ s.1.val ++ rest = v.val ++ xs) (fun w => w.val = v.val ++ xs)
    ?_ ⟨xs,yields,rfl⟩ run
  rintro ⟨u,j⟩ r ⟨rest,more,sum⟩ step
  unfold alloc.vec.Vec.extendStep at step
  cases more with
  | nil stop =>
    simp only [stop,bind_ok] at step
    obtain rfl := ok_injective step
    simpa using sum
  | cons next tail =>
    simp only [next,bind_ok] at step
    obtain ⟨o,eo,step⟩ := got step
    obtain rfl := ok_injective step
    exact ⟨_,tail,by rw [PartialLoop.pushed _ eo]; simpa using sum⟩

/-- A flag that is still off is set at the next place. -/
theorem set_next {T : Type} {f : T → Bool} {steps : List T} {n i : Nat} (at_ : i = steps.length) (lt : i < n) (b : Bool) :
    (steps.map f ++ List.replicate (n-steps.length) false).set i b = steps.map f ++ b :: List.replicate (n-(steps.length+1)) false := by
  subst at_
  rw [show n-steps.length = (n-(steps.length+1))+1 by omega,List.replicate_succ]
  simp

theorem still {T : Type} {f : T → Bool} {steps : List T} {n : Nat} (lt : steps.length < n) :
    steps.map f ++ List.replicate (n-steps.length) false = steps.map f ++ false :: List.replicate (n-(steps.length+1)) false := by
  rw [show n-steps.length = (n-(steps.length+1))+1 by omega,List.replicate_succ]

variable [Calls σ]

theorem note_sound {n : Nat} {steps : List Step} {plan next : Sections} {s : Step} {parts : alloc.vec.Vec PatchSec}
    (sums : Sums n steps plan) (at_ : s.i.val = steps.length) (lt : steps.length < n)
    (named : bald_input_types.SectionId.from_usize_unchecked s.i = ok s.id) (made : parts.val = plan.parts.val ++ s.made)
    (run : note_section { plan with parts := parts } s.i s.planned s.field s.sec.body.len = ok next) : Sums n (steps ++ [s]) next := by
  have i_ : s.i.val = steps.length := at_
  have flag {v v' : alloc.vec.Vec Bool} {f : Step → Bool} {x} {back : Bool → alloc.vec.Vec Bool} (old : v.val = steps.map f ++ List.replicate (n-steps.length) false)
      (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v s.i = ok (x,back)) (e : back true = v') (yes : f s = true) :
      v'.val = (steps ++ [s]).map f ++ List.replicate (n-(steps ++ [s]).length) false := by
    rw [← e,(PartialLoop.got_mut _ h).2 true,old,set_next i_ (i_ ▸ lt)]
    simp [yes]
  have none_ {f : Step → Bool} {v : List Bool} (old : v = steps.map f ++ List.replicate (n-steps.length) false) (no : f s = false) :
      v = (steps ++ [s]).map f ++ List.replicate (n-(steps ++ [s]).length) false := by
    rw [old,still lt]
    simp [no]
  unfold note_section at run
  cases h : s.planned with
  | Nothing =>
    rw [h] at run
    obtain rfl := ok_injective run
    exact ⟨by simp [made,sums.parts],by simp [sums.drifted,Step.drifted,h],none_ sums.patched (by simp [Step.patched,h]),none_ sums.resized (by simp [Step.resized,h]),
      by simp [sums.relocations,Step.defers,h],by simp [sums.symbols,Step.defers,h],by simp [sums.frames,Step.defers,h],by simp [sums.sizes,Step.resized,h],
      by simp [sums.tails,Step.tails,h],by simp [sums.routes,Step.routes,h]⟩
  | Unplaced =>
    rw [h] at run; dsimp only at run
    step_ run as id' en
    obtain rfl := ok_injective (named.symm.trans en)
    step_ run as v ev
    obtain rfl := ok_injective run
    exact ⟨by simp [made,sums.parts],by simp [PartialLoop.pushed _ ev,sums.drifted,Step.drifted,h],none_ sums.patched (by simp [Step.patched,h]),none_ sums.resized (by simp [Step.resized,h]),
      by simp [sums.relocations,Step.defers,h],by simp [sums.symbols,Step.defers,h],by simp [sums.frames,Step.defers,h],by simp [sums.sizes,Step.resized,h],
      by simp [sums.tails,Step.tails,h],by simp [sums.routes,Step.routes,h]⟩
  | Kept =>
    rw [h] at run; dsimp only at run
    step_ run as ⟨x,back⟩ eb
    step_ run as id' en
    obtain rfl := ok_injective (named.symm.trans en)
    step_ run as v ev
    obtain rfl := ok_injective run
    exact ⟨by simp [made,sums.parts],by simp [PartialLoop.pushed _ ev,sums.drifted,Step.drifted,h],flag sums.patched eb rfl (by simp [Step.patched,h]),none_ sums.resized (by simp [Step.resized,h]),
      by simp [sums.relocations,Step.defers,h],by simp [sums.symbols,Step.defers,h],by simp [sums.frames,Step.defers,h],by simp [sums.sizes,Step.resized,h],
      by simp [sums.tails,Step.tails,h],by simp [sums.routes,Step.routes,h]⟩
  | Defer k =>
    rw [h] at run; dsimp only at run
    step_ run as ⟨rel,sym,fra⟩ er
    step_ run as id' en
    obtain rfl := ok_injective (named.symm.trans en)
    step_ run as v ev
    obtain rfl := ok_injective run
    cases k with
    | Relocations =>
      step_ er as w ew
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.injEq .. ▸ ok_injective er
      exact ⟨by simp [made,sums.parts],by simp [PartialLoop.pushed _ ev,sums.drifted,Step.drifted,h],none_ sums.patched (by simp [Step.patched,h]),none_ sums.resized (by simp [Step.resized,h]),
        by simp [PartialLoop.pushed _ ew,sums.relocations,Step.defers,h],by simp [sums.symbols,Step.defers,h],by simp [sums.frames,Step.defers,h],by simp [sums.sizes,Step.resized,h],
        by simp [sums.tails,Step.tails,h],by simp [sums.routes,Step.routes,h]⟩
    | Symbols =>
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.injEq .. ▸ ok_injective er
      exact ⟨by simp [made,sums.parts],by simp [PartialLoop.pushed _ ev,sums.drifted,Step.drifted,h],none_ sums.patched (by simp [Step.patched,h]),none_ sums.resized (by simp [Step.resized,h]),
        by simp [sums.relocations,Step.defers,h],by simp [Step.defers,h],by simp [sums.frames,Step.defers,h],by simp [sums.sizes,Step.resized,h],
        by simp [sums.tails,Step.tails,h],by simp [sums.routes,Step.routes,h]⟩
    | Frames =>
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.injEq .. ▸ ok_injective er
      exact ⟨by simp [made,sums.parts],by simp [PartialLoop.pushed _ ev,sums.drifted,Step.drifted,h],none_ sums.patched (by simp [Step.patched,h]),none_ sums.resized (by simp [Step.resized,h]),
        by simp [sums.relocations,Step.defers,h],by simp [sums.symbols,Step.defers,h],by simp [Step.defers,h],by simp [sums.sizes,Step.resized,h],
        by simp [sums.tails,Step.tails,h],by simp [sums.routes,Step.routes,h]⟩
  | Grown tail routes =>
    rw [h] at run; dsimp only at run
    step_ run as tails et
    step_ run as all ea
    step_ run as size ez
    obtain rfl := ok_injective ez
    step_ run as sizes es
    step_ run as ⟨x,back⟩ eb
    step_ run as ⟨y,back'⟩ eb'
    step_ run as id' en
    obtain rfl := ok_injective (named.symm.trans en)
    step_ run as v ev
    obtain rfl := ok_injective run
    exact ⟨by simp [made,sums.parts],by simp [PartialLoop.pushed _ ev,sums.drifted,Step.drifted,h],flag sums.patched eb' rfl (by simp [Step.patched,h]),flag sums.resized eb rfl (by simp [Step.resized,h]),
      by simp [sums.relocations,Step.defers,h],by simp [sums.symbols,Step.defers,h],by simp [sums.frames,Step.defers,h],by simp [PartialLoop.pushed _ es,sums.sizes,Step.resized,h],
      by simp [extended rfl (.ofOption tail) et,sums.tails,Step.tails,h],by simp [extended rfl (.ofVec routes) ea,sums.routes,Step.routes,h]⟩

/-- What a step says is what `planned_section` says about its section. -/
structure Step.Sound (pb : Record) (fp : bald_input_fingerprint.Fingerprint) (data output : Slice Std.U8) (windows : List bald_input_patch_spans.union.WindowUnion)
    (blob : Std.Usize) (incremental : Bool) (k : Nat) (s : Step) : Prop where
  i : s.i.val = k
  sec : fp.secs.val[k]? = some s.sec
  windows : windows[k]? = some s.windows
  named : bald_input_types.SectionId.from_usize_unchecked s.i = ok s.id
  check : bald_input_cache_fingerprint.PatchBlobView.check pb s.id = ok s.check
  good : ∃ old seen kind, PlanStep.Recorded pb s.i s.check old ∧
    PlanStep.Asked pb fp data output s.i s.id s.sec s.windows seen kind ∧
    PlanStep.Planned.Good pb fp data output s.i s.id s.sec s.windows blob incremental old seen kind s.made s.planned

/-- The cache holds the sizes from `first` on, four bytes for each section that is `sized`. -/
def Placed (first : Nat) (steps : List Step) : Prop :=
  ∀ (k : Nat) s, steps[k]? = some s → s.field.val = (first + 4 * (steps.take k).countP Step.sized) % UScalar.size .Usize

/-- **All sections of a plan.** Each section of the input has its step, in order, and the plan is their sum. -/
theorem sections_sound {pb : Record} {fp : bald_input_fingerprint.Fingerprint} {data output : Slice Std.U8} {windows} {blob : Std.Usize} {incremental : Bool}
    {plan : Sections} (run : planned_sections pb fp data output windows blob incremental = ok (some plan)) :
    ∃ steps : List Step, steps.length = fp.secs.val.length ∧ Sums steps.length steps plan ∧
      (∃ first, bald_input_cache_fingerprint.PatchBlobView.section_sizes_offset pb = ok first ∧ Placed (blob.val + first.val) steps) ∧
      ∀ (k : Nat) s, steps[k]? = some s → s.Sound pb fp data output windows.val blob incremental k := by
  unfold planned_sections at run
  dsimp only at run
  step_ run as off eo
  step_ run as first e1
  step_ run as field e2
  have begins := PlanParts.sum (a := blob) (b := first) e2 (by simp)
  step_ run as win ew
  obtain rfl := ok_injective ew
  step_ run as it ei
  step_ run as iter en
  unfold planned_sections_loop at run
  have deref : fp.secs.deref.val = fp.secs.val := Slice.from_val _ _
  have starts : iter.iter.slice = fp.secs.deref ∧ iter.iter.i = 0 ∧ iter.count.val = 0 := by
    unfold core.slice.Slice.iter at ei
    obtain rfl := ok_injective ei
    simp [core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default] at en
    subst en
    exact ⟨rfl,rfl,rfl⟩
  have offs : off.val = List.replicate fp.secs.val.length false := by
    obtain ⟨v,e,at_,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false (alloc.vec.Vec.len fp.secs) rfl)
    obtain rfl := ok_injective (e.symm.trans eo)
    exact at_
  have ends := PartialLoop.returns
    (fun x : _ × Sections × Std.Usize × alloc.vec.Vec bald_input_patch_spans.union.WindowUnion => ∃ steps : List Step,
      x.1.iter.slice = fp.secs.deref ∧ x.1.iter.i = steps.length ∧ x.1.count.val = steps.length ∧ steps.length ≤ fp.secs.val.length ∧
      x.2.2.2.val = windows.val.drop steps.length ∧
      (x.2.2.1.val = (blob.val + first.val + 4 * steps.countP Step.sized) % UScalar.size .Usize ∧ Placed (blob.val + first.val) steps) ∧ Sums fp.secs.val.length steps x.2.1 ∧
      ∀ (k : Nat) s, steps[k]? = some s → s.Sound pb fp data output windows.val blob incremental k)
    (fun r : Option Sections => ∀ plan, r = some plan → ∃ steps : List Step, steps.length = fp.secs.val.length ∧ Sums steps.length steps plan ∧
      Placed (blob.val + first.val) steps ∧ ∀ (k : Nat) s, steps[k]? = some s → s.Sound pb fp data output windows.val blob incremental k)
    ?_ ⟨[],starts.1,by simpa using starts.2.1,by simpa using starts.2.2,by simp,by simp,⟨by simpa using begins,by simp [Placed]⟩,
      ⟨rfl,rfl,by simpa using offs,by simpa using offs,rfl,by simp,by simp,rfl,rfl,rfl⟩,by simp⟩ run
  · obtain ⟨steps,len,sums,placed,sound⟩ := ends plan rfl
    exact ⟨steps,len,sums,⟨first,e1,placed⟩,sound⟩
  rintro ⟨iter,plan,field,win⟩ r ⟨steps,slice,at_,count,le,rest,⟨cursor,placed⟩,sums,sound⟩ body
  dsimp only at slice at_ count rest cursor sums
  unfold planned_sections_loop.body core.iter.adapters.enumerate.IteratorEnumerate.next at body
  step_ body as ⟨found,iter'⟩ ef
  step_ ef as ⟨here,inner⟩ eh
  have reads := PartialLoop.next_element _ eh
  cases here with
  | none =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective ef)
    obtain rfl := ok_injective body
    rintro q ⟨⟩
    have all : steps.length = fp.secs.val.length := by
      have := (reads.2.1 rfl).1
      rw [slice,at_,deref] at this
      exact Nat.le_antisymm le this
    exact ⟨steps,all,all ▸ sums,placed,sound⟩
  | some sec =>
    step_ ef as count' ec
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective ef)
    have there := (reads.2.2 _ rfl).1
    rw [slice,at_,deref] at there
    have lt : steps.length < fp.secs.val.length := (List.getElem?_eq_some_iff.mp there).1
    step_ body as id named
    step_ body as check checked
    step_ body as big eb
    step_ body as field' e3
    step_ body as ⟨first,win'⟩ ew
    rcases first with _ | w <;> (step_ body as c ec'; have ec' := ok_injective ec'; subst ec'; dsimp only at body)
    · step_ body as c ec'
      obtain rfl := ok_injective ec'
      obtain rfl := ok_injective body
      rintro q ⟨⟩
    have here : windows.val[steps.length]? = some w ∧ win'.val = windows.val.drop (steps.length+1) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next at ew
      split at ew
      · cases (Prod.mk.inj (ok_injective ew)).1
      · rename_i hd tl eq
        obtain ⟨a,b⟩ := Prod.mk.inj (ok_injective ew)
        obtain rfl := Option.some.inj a
        rw [rest] at eq
        subst b
        refine ⟨?_,?_⟩
        · rw [← List.head?_drop,eq]; rfl
        · rw [← List.tail_drop,eq]; exact alloc.vec.Vec.from_val _ _
    step_ body as ⟨planned,parts⟩ ep
    rcases planned with _ | planned <;> (step_ body as c ec'; have ec' := ok_injective ec'; subst ec'; dsimp only at body)
    · step_ body as c ec'
      obtain rfl := ok_injective ec'
      obtain rfl := ok_injective body
      rintro q ⟨⟩
    step_ body as next en'
    obtain rfl := ok_injective body
    obtain ⟨old,seen,kind,made,was,asked,sum,good⟩ := PlanStep.planned_sound ep
    let s : Step := ⟨iter.count,id,sec,w,check,field,planned,made⟩
    have big_ : s.sized = big := by
      unfold Step.sized
      dsimp only [s]
      clear checked ep was
      cases check <;> exact ok_injective eb
    have cursor' : field'.val = (blob.val + first.val + 4 * (steps ++ [s]).countP Step.sized) % UScalar.size .Usize := by
      rw [List.countP_append]
      cases big with
      | true =>
        rw [ite_eq_left rfl] at e3
        rw [PlanParts.sum (a := field) (b := 4#usize) e3 (by either),cursor]
        simp [big_]
        congr 1
      | false =>
        rw [ite_eq_right (by simp)] at e3
        obtain rfl := ok_injective e3
        rw [cursor]
        simp [big_]
    have placed' : Placed (blob.val + first.val) (steps ++ [s]) := by
      intro k t at'
      rcases Nat.lt_trichotomy k steps.length with lt' | rfl | gt
      · rw [List.getElem?_append_left lt'] at at'
        rw [List.take_append_of_le_length (Nat.le_of_lt lt')]
        exact placed k t at'
      · simp at at'
        subst at'
        simpa using cursor
      · rw [List.getElem?_eq_none (by simp; omega)] at at'
        cases at'
    refine ⟨steps ++ [s],reads.1.trans slice,?_,?_,by simpa using lt,by simpa using here.2,⟨cursor',placed'⟩,note_sound (s := s) sums count lt named sum en',?_⟩
    · simpa [at_] using (reads.2.2 _ rfl).2
    · have := UScalar.add_equiv iter.count 1#usize
      rw [ec] at this
      simpa [count] using this.2.1
    · intro k t at'
      rcases Nat.lt_trichotomy k steps.length with lt' | rfl | gt
      · rw [List.getElem?_append_left lt'] at at'
        exact sound k t at'
      · simp at at'
        subst at'
        exact ⟨count,there,here.1,named,checked,old,seen,kind,was,asked,good⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at at'
        cases at'

#print axioms note_sound
#print axioms sections_sound

end PlanLoop
