import WasmResolution
import PartialLoop
import ParseRun

/-! Which object keeps each COMDAT group (`bald_wasm_resolution::comdat`): the first with the group, as in the Lean linker. This is
about functions, data, globals and tags. Custom sections in groups are left out. -/
open Aeneas Aeneas.Std Result bald_wasm_resolution ParseRun
open bald_wasm_object.object (Object Chunk Comdat ComdatKind Custom)
namespace WasmGroups
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
-- The overflow modes differ in some steps.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

deriving instance DecidableEq for bald_wasm_object.object.ComdatKind

theorem index_mut_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} {back}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := PartialLoop.got_mut _ h

/-- A member of a group. Functions, globals and tags are counted without imports. -/
abbrev Place := ComdatKind × Nat

/-- Whether an object has lost a member. -/
def lost (code data globals : List Chunk) (tags : List Bool) : Place → Option Bool
  | (.Function,i) => code[i]?.map (·.discarded)
  | (.Data,i) => data[i]?.map (·.discarded)
  | (.Global,i) => globals[i]?.map (·.discarded)
  | (.Tag,i) => tags[i]?
  | (.Custom,_) => none

/-- What a member of a group in the file stands for, given how many functions, globals and tags are imported. -/
def place (functions globals tags : Nat) (e : ComdatKind × Std.U32) : Place :=
  (e.1,match e.1 with
    | .Function => e.2.val-functions
    | .Global => e.2.val-globals
    | .Tag => e.2.val-tags
    | _ => e.2.val)

/-- Members come after the imports of their kind. The parser checks that. -/
def After (functions globals tags : Nat) (e : ComdatKind × Std.U32) : Prop :=
  match e.1 with
    | .Function => functions ≤ e.2.val
    | .Global => globals ≤ e.2.val
    | .Tag => tags ≤ e.2.val
    | _ => True

theorem less {x y z : Std.Usize} (h : x - y = ok z ∨ lift (Std.Usize.wrapping_sub x y) = ok z) (le : y.val ≤ x.val) : z.val = x.val-y.val := by
  obtain ⟨w,e,v,n⟩ := Straight.minusSize x y le
  rcases h with h | h
  · rw [e] at h; cases same h; exact n
  · rw [← same h,v]; exact n

/-- Each member of a group gets the decision about it. -/
theorem members_exact {functions globals tags : Std.Usize} {kept : Bool} {es : Slice (ComdatKind × Std.U32)} {v v1 v2 v3 v4} {r}
    (run : comdat.select_loop1_loop0 ⟨es,0⟩ v v1 v2 v3 v4 functions globals tags kept = ok r)
    (after : ∀ e ∈ es.val, After functions.val globals.val tags.val e) :
    ∀ p : Place, p.1 ≠ .Custom → lost r.2.2.1.val r.2.2.2.1.val r.1.val r.2.1.val p =
      if p ∈ es.val.map (place functions.val globals.val tags.val) then some !kept else lost v2.val v3.val v.val v1.val p := by
  unfold comdat.select_loop1_loop0 at run
  refine PartialLoop.returns (inv := fun x => x.1.slice = es ∧ ∀ p : Place, p.1 ≠ .Custom → lost x.2.2.2.1.val x.2.2.2.2.1.val x.2.1.val x.2.2.1.val p =
      if p ∈ (es.val.take x.1.i).map (place functions.val globals.val tags.val) then some !kept else lost v2.val v3.val v.val v1.val p)
    (post := fun r => ∀ p : Place, p.1 ≠ .Custom → lost r.2.2.1.val r.2.2.2.1.val r.1.val r.2.1.val p =
      if p ∈ es.val.map (place functions.val globals.val tags.val) then some !kept else lost v2.val v3.val v.val v1.val p)
    ?_ ⟨rfl,fun p _ => by simp⟩ run
  rintro ⟨it,w,w1,w2,w3,w4⟩ r ⟨rfl,sofar⟩ one
  simp only at sofar one
  unfold comdat.select_loop1_loop0.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases o with
  | none =>
    cases same one
    rw [List.take_of_length_le (none_ rfl).1] at sofar
    exact sofar
  | some e =>
    obtain ⟨at_,step_⟩ := some_ e rfl
    have within := after e (List.mem_of_getElem? at_)
    -- The rest is about one member.
    suffices step : ∃ u u1 u2 u3 u4, r = ControlFlow.cont (it',u,u1,u2,u3,u4) ∧ ∀ p : Place, p.1 ≠ .Custom →
        lost u2.val u3.val u.val u1.val p = if p = place functions.val globals.val tags.val e then some !kept else lost w2.val w3.val w.val w1.val p by
      obtain ⟨u,u1,u2,u3,u4,rfl,step⟩ := step
      refine ⟨slice_,fun p np => ?_⟩
      simp only [step p np,step_,List.take_add_one,at_,Option.toList_some,List.map_append,List.map_cons,List.map_nil,List.mem_append,
        List.mem_singleton,sofar p np]
      by_cases a : p = place functions.val globals.val tags.val e <;> by_cases b : p ∈ (it.slice.val.take it.i).map (place functions.val globals.val tags.val) <;> simp [a,b]
    obtain ⟨kind,index⟩ := e
    obtain ⟨n,cast,one⟩ := bind_ok.mp one
    have n_ : n.val = index.val := by rw [← same cast]; exact widened index
    have set_ : ∀ {l : List Chunk} {i j : Nat} {c : Chunk}, l[i]? = some c → ((l.set i {c with grouped := true, discarded := !kept})[j]?).map (·.discarded) =
        if j = i then some !kept else l[j]?.map (·.discarded) := by
      intro l i j c h
      rw [List.getElem?_set]
      have := (List.getElem?_eq_some_iff.mp h).1
      by_cases e : i = j
      · subst e; simp [this]
      · simp [e,Ne.symm e]
    cases kind with
    | Data =>
      obtain ⟨⟨c,back⟩,got,one⟩ := bind_ok.mp one
      obtain ⟨c1,marked,one⟩ := bind_ok.mp one
      obtain ⟨here,put⟩ := index_mut_vec got
      refine ⟨_,_,_,_,_,(same one).symm,fun p np => ?_⟩
      obtain ⟨k,j⟩ := p
      have c1_ : c1 = {c with grouped := true, discarded := !kept} := by rw [← same marked]; cases kept <;> rfl
      cases k <;> simp only [lost,place,Prod.mk.injEq,reduceCtorEq,false_and,true_and,ite_false]
      rw [put,c1_,n_]; exact set_ (n_ ▸ here)
    | Function =>
      obtain ⟨m,sub_,one⟩ := bind_ok.mp one
      have m_ := less (by first | exact .inl sub_ | exact .inr sub_) (by rw [n_]; exact within)
      obtain ⟨⟨c,back⟩,got,one⟩ := bind_ok.mp one
      obtain ⟨c1,marked,one⟩ := bind_ok.mp one
      obtain ⟨here,put⟩ := index_mut_vec got
      refine ⟨_,_,_,_,_,(same one).symm,fun p np => ?_⟩
      obtain ⟨k,j⟩ := p
      have c1_ : c1 = {c with grouped := true, discarded := !kept} := by rw [← same marked]; cases kept <;> rfl
      cases k <;> simp only [lost,place,Prod.mk.injEq,reduceCtorEq,false_and,true_and,ite_false]
      rw [put,c1_,← n_,← m_]; exact set_ here
    | Global =>
      obtain ⟨m,sub_,one⟩ := bind_ok.mp one
      have m_ := less (by first | exact .inl sub_ | exact .inr sub_) (by rw [n_]; exact within)
      obtain ⟨⟨c,back⟩,got,one⟩ := bind_ok.mp one
      obtain ⟨c1,marked,one⟩ := bind_ok.mp one
      obtain ⟨here,put⟩ := index_mut_vec got
      refine ⟨_,_,_,_,_,(same one).symm,fun p np => ?_⟩
      obtain ⟨k,j⟩ := p
      have c1_ : c1 = {c with grouped := true, discarded := !kept} := by rw [← same marked]; cases kept <;> rfl
      cases k <;> simp only [lost,place,Prod.mk.injEq,reduceCtorEq,false_and,true_and,ite_false]
      rw [put,c1_,← n_,← m_]; exact set_ here
    | Tag =>
      obtain ⟨m,sub_,one⟩ := bind_ok.mp one
      have m_ := less (by first | exact .inl sub_ | exact .inr sub_) (by rw [n_]; exact within)
      obtain ⟨⟨c,back⟩,got,one⟩ := bind_ok.mp one
      obtain ⟨here,put⟩ := index_mut_vec got
      refine ⟨_,_,_,_,_,(same one).symm,fun p np => ?_⟩
      obtain ⟨k,j⟩ := p
      cases k <;> simp only [lost,place,Prod.mk.injEq,reduceCtorEq,false_and,true_and,ite_false]
      rw [put,← n_,← m_,List.getElem?_set]
      have := (List.getElem?_eq_some_iff.mp here).1
      by_cases e : m.val = j
      · subst e; simp [this]
      · simp [e,Ne.symm e]
    | Custom =>
      obtain ⟨⟨s,back⟩,_,one⟩ := bind_ok.mp one
      obtain ⟨s1,_,one⟩ := bind_ok.mp one
      refine ⟨_,_,_,_,_,(same one).symm,fun p np => ?_⟩
      rw [ite_eq_right]
      rintro rfl
      exact np rfl

/-! ## The groups of an object -/

/-- What Bald's sets of names have to do. -/
structure Sets (has : hashbrown_1.set.HashSet Str foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global → Str → Prop)
    (refused : hashbrown_1.set.HashSet String foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global → Str → Prop) : Prop where
  contains : ∀ {s z b}, hashbrown_1.set.HashSet.contains alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
    foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
    Str.Insts.CoreHashHash (equivalent.Equivalent.Blanket Str.Insts.CoreCmpEq alloc.string.String.Insts.CoreBorrowBorrowStr) s z = ok b →
      (b = true ↔ refused s z)
  insert : ∀ {s z b s'}, hashbrown_1.set.HashSet.insert (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq) (Shared0T.Insts.CoreHashHash Str.Insts.CoreHashHash)
    foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
    s z = ok (b,s') → (b = true ↔ ¬has s z) ∧ ∀ y, has s' y ↔ has s y ∨ y = z

inductive Each {α β : Type} (R : β → α → β → Prop) : β → List α → β → Prop
  | nil {b} : Each R b [] b
  | cons {b c d x l} : R b x c → Each R c l d → Each R b (x::l) d

theorem Each.snoc {α β : Type} {R : β → α → β → Prop} {b c d x l} (h : Each R b l c) (one : R c x d) : Each R b (l ++ [x]) d := by
  induction h with
  | nil => exact .cons one .nil
  | cons a _ ih => exact .cons a (ih one)

open Classical in
/-- A group is decided on: the object keeps it if nobody has it yet, and its members get the decision. The state is what the object has
lost and who has a group already. LTO can refuse a group for all objects. -/
def Decides (refused : Str → Prop) (functions globals tags : Nat) (s : (Place → Option Bool) × (Str → Prop)) (c : Comdat)
    (t : (Place → Option Bool) × (Str → Prop)) : Prop :=
  (∀ p : Place, p.1 ≠ .Custom → t.1 p = if p ∈ c.entries.val.map (place functions globals tags) then some (decide (refused c.«name» ∨ s.2 c.«name»)) else s.1 p) ∧
    ∀ y, t.2 y ↔ s.2 y ∨ y = c.«name» ∧ ¬refused c.«name»

open Classical in
theorem groups_exact {functions globals tags : Std.Usize} {cs : Slice Comdat} {v v1 v2 v3 v4 hs selected} {r} {has refused} (sets : Sets has refused)
    (run : comdat.select_loop1 ⟨cs,0⟩ v v1 v2 v3 hs v4 selected functions globals tags = ok r)
    (after : ∀ c ∈ cs.val, ∀ e ∈ c.entries.val, After functions.val globals.val tags.val e) :
    Each (Decides (refused hs) functions.val globals.val tags.val) (lost v2.val v3.val v.val v1.val,has selected) cs.val
      (lost r.2.2.1.val r.2.2.2.1.val r.1.val r.2.1.val,has r.2.2.2.2.2) := by
  unfold comdat.select_loop1 at run
  refine PartialLoop.returns (inv := fun x => x.1.slice = cs ∧ Each (Decides (refused hs) functions.val globals.val tags.val)
      (lost v2.val v3.val v.val v1.val,has selected) (cs.val.take x.1.i) (lost x.2.2.2.1.val x.2.2.2.2.1.val x.2.1.val x.2.2.1.val,has x.2.2.2.2.2.2))
    (post := fun r => Each (Decides (refused hs) functions.val globals.val tags.val) (lost v2.val v3.val v.val v1.val,has selected) cs.val
      (lost r.2.2.1.val r.2.2.2.1.val r.1.val r.2.1.val,has r.2.2.2.2.2)) ?_ ⟨rfl,by simpa using Each.nil⟩ run
  rintro ⟨it,w,w1,w2,w3,w4,sel⟩ r ⟨rfl,sofar⟩ one
  simp only at sofar one
  unfold comdat.select_loop1.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases o with
  | none =>
    cases same one
    rw [List.take_of_length_le (none_ rfl).1] at sofar
    exact sofar
  | some c =>
    obtain ⟨at_,step_⟩ := some_ c rfl
    obtain ⟨b,refused_,one⟩ := bind_ok.mp one
    have refused_ := sets.contains refused_
    obtain ⟨⟨sel',kept⟩,taken,one⟩ := bind_ok.mp one
    have taken : (kept = true ↔ ¬(refused hs c.«name» ∨ has sel c.«name»)) ∧ ∀ y, has sel' y ↔ has sel y ∨ y = c.«name» ∧ ¬refused hs c.«name» := by
      rcases tested taken with ⟨y,taken⟩ | ⟨n,taken⟩
      · have := same taken; simp only [Prod.mk.injEq] at this
        obtain ⟨rfl,rfl⟩ := this
        have := refused_.mp y
        exact ⟨by simp [this],fun y => by simp [this]⟩
      · obtain ⟨⟨b1,s2⟩,put,taken⟩ := bind_ok.mp taken
        have := same taken; simp only [Prod.mk.injEq] at this
        obtain ⟨rfl,rfl⟩ := this
        obtain ⟨p,q⟩ := sets.insert put
        have : ¬refused hs c.«name» := fun c => n (refused_.mpr c)
        exact ⟨by simp [this,p],fun y => by simp [this,q]⟩
    obtain ⟨it2,into_,one⟩ := bind_ok.mp one
    have into_ : it2 = ⟨alloc.vec.Vec.deref c.entries,0⟩ := by
      have : core.slice.Slice.iter (alloc.vec.Vec.deref c.entries) = ok it2 := by simpa [alloc.vec.IntoIteratorSharedVec.into_iter] using into_
      exact (same this).symm
    subst into_
    obtain ⟨⟨u,u1,u2,u3,u4⟩,members,one⟩ := bind_ok.mp one
    cases same one
    have entries_ : (alloc.vec.Vec.deref c.entries).val = c.entries.val := by simp [alloc.vec.Vec.deref]
    refine ⟨slice_,?_⟩
    simp only [step_,List.take_add_one,at_,Option.toList_some]
    refine sofar.snoc ⟨fun p np => ?_,taken.2⟩
    have := members_exact members (by rw [entries_]; exact after c (List.mem_of_getElem? at_)) p np
    refine this.trans ?_
    have flag : (!kept) = decide (refused hs c.«name» ∨ has sel c.«name») := by
      rw [Bool.eq_iff_iff,decide_eq_true_eq]
      cases kept <;> simp at taken ⊢ <;> tauto
    rw [flag,entries_]

def lostOf (o : Object) : Place → Option Bool := lost o.code.val o.data.val o.defined_globals.val o.discarded_tags.val

/-- Nothing is lost yet. -/
def whole (c : Chunk) : Chunk := {c with discarded := false}

/-- What the loop over chunks makes of a slice, up to `k`. -/
def Upto {T : Type} (f : T → T) (l : List T) (k : Nat) (back : core.slice.iter.IterMut T → core.slice.iter.IterMut T) : Prop :=
  ∀ im : core.slice.iter.IterMut T, im.slice.val.length = l.length → (back im).slice.val.length = l.length ∧
    ∀ j, (back im).slice.val[j]? = if j < k then l[j]?.map f else im.slice.val[j]?

theorem Upto.next {T : Type} {f : T → T} {l : List T} {k : Nat} {back} (h : Upto f l k back) {x : T} (at_ : l[k]? = some x) :
    Upto f l (k+1) fun im => back {im with slice := im.slice.setAtNat k (f x)} := by
  intro im size
  obtain ⟨a,b⟩ := h {im with slice := im.slice.setAtNat k (f x)} (by simpa [Slice.setAtNat] using size)
  refine ⟨a,fun j => ?_⟩
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  refine (b j).trans ?_
  simp only [Slice.setAtNat,Slice.from_val]
  by_cases c : j < k
  · rw [ite_eq_left c,ite_eq_left (by omega)]
  · rw [ite_eq_right c,List.getElem?_set]
    by_cases e : k = j
    · subst e; simp [at_,size ▸ lt]
    · rw [ite_eq_right e,ite_eq_right (by omega)]

theorem keep_exact {s t : Slice Chunk} (run : comdat.keep s = ok t) : t.val = s.val.map whole := by
  unfold comdat.keep at run
  obtain ⟨⟨it,back⟩,start,run⟩ := bind_ok.mp run
  have := same start
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨done_,run_,run⟩ := bind_ok.mp run
  cases same run
  unfold comdat.keep_loop at run_
  have := PartialLoop.returns (inv := fun x => x.1.slice = s ∧ Upto whole s.val x.1.i x.2)
    (post := fun r => r.slice.val.length = s.val.length ∧ ∀ j, r.slice.val[j]? = s.val[j]?.map whole) (by
      rintro ⟨⟨sl,i⟩,back⟩ r ⟨rfl,seen⟩ one
      simp only at seen one
      unfold comdat.keep_loop.body core.slice.iter.IteratorIterMut.next at one
      by_cases lt : i < sl.val.length
      · have lt' : i < sl.len.val := lt
        simp only [lt',_root_.dite_true] at one
        obtain ⟨⟨o,it',nb⟩,first,one⟩ := bind_ok.mp one
        have := same first
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl,rfl,rfl⟩ := this
        cases same one
        exact ⟨rfl,seen.next (List.getElem?_eq_getElem lt)⟩
      · have lt' : ¬i < sl.len.val := lt
        simp only [lt',_root_.dite_false] at one
        obtain ⟨⟨o,it',nb⟩,first,one⟩ := bind_ok.mp one
        have := same first
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl,rfl,rfl⟩ := this
        cases same one
        obtain ⟨a,b⟩ := seen ⟨sl,i⟩ rfl
        refine ⟨a,fun j => (b j).trans ?_⟩
        split
        · rfl
        · have out : sl.val.length ≤ j := by omega
          simp [List.getElem?_eq_none out]) ⟨rfl,fun im size => ⟨size,fun j => by simp⟩⟩ run_
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map]
  exact this.2 j

open Classical in
/-- **The groups of one object.** At first nothing is lost, and then each group in turn is decided on. -/
theorem select_exact {o o' : Object} {selected selected'} {has refused} (sets : Sets has refused) (run : comdat.select o selected = ok (o',selected'))
    (after : ∀ c ∈ o.comdats.val, ∀ e ∈ c.entries.val, After o.imports.val.length o.globals.val.length o.tag_imports.val.length e) :
    Each (Decides (refused o.rejected_comdats) o.imports.val.length o.globals.val.length o.tag_imports.val.length)
      (fun p => (lostOf o p).map fun _ => false,has selected) o.comdats.val (lostOf o',has selected') ∧
    o' = {o with code := o'.code, data := o'.data, defined_globals := o'.defined_globals, discarded_tags := o'.discarded_tags, custom := o'.custom} := by
  unfold comdat.select at run
  obtain ⟨⟨s1,b1⟩,d1,run⟩ := bind_ok.mp run
  obtain ⟨t1,k1,run⟩ := bind_ok.mp run
  obtain ⟨⟨s2,b2⟩,d2,run⟩ := bind_ok.mp run
  obtain ⟨t2,k2,run⟩ := bind_ok.mp run
  obtain ⟨⟨s3,b3⟩,d3,run⟩ := bind_ok.mp run
  obtain ⟨t3,k3,run⟩ := bind_ok.mp run
  obtain ⟨⟨it,b4⟩,_,run⟩ := bind_ok.mp run
  obtain ⟨back,_,run⟩ := bind_ok.mp run
  obtain ⟨⟨s5,b5⟩,d5,run⟩ := bind_ok.mp run
  obtain ⟨t5,fill,run⟩ := bind_ok.mp run
  obtain ⟨it1,into_,run⟩ := bind_ok.mp run
  obtain ⟨⟨u,u1,u2,u3,u4,sel⟩,groups,run⟩ := bind_ok.mp run
  have := same run
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  refine ⟨?_,rfl⟩
  have into_ : it1 = ⟨alloc.vec.Vec.deref o.comdats,0⟩ := by
    have : core.slice.Slice.iter (alloc.vec.Vec.deref o.comdats) = ok it1 := by simpa [alloc.vec.IntoIteratorSharedVec.into_iter] using into_
    exact (same this).symm
  subst into_
  have comdats_ : (alloc.vec.Vec.deref o.comdats).val = o.comdats.val := by simp [alloc.vec.Vec.deref]
  have result := groups_exact sets groups (by rw [comdats_]; simpa using after)
  have through : ∀ {T : Type} {v : alloc.vec.Vec T} {s b} {t : Slice T}, lift (alloc.vec.Vec.deref_mut v) = ok (s,b) → s.val = v.val ∧ (b t).val = t.val := by
    intro T v s b t h
    have := same h
    simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    exact ⟨rfl,rfl⟩
  have tags_ : t5.val = List.replicate s5.length false := by
    have := core.slice.Slice.fill.spec core.clone.CloneBool s5 false (by simp [core.clone.CloneBool])
    rw [fill] at this
    simpa using (by simpa using this : _ ∧ _).2
  have start : lost (b1 t1).val (b2 t2).val (b3 t3).val (b5 t5).val = fun p => (lostOf o p).map fun _ => false := by
    funext ⟨k,i⟩
    have flags : ∀ {l : List Chunk}, ((l.map whole)[i]?).map (·.discarded) = (l[i]?.map (·.discarded)).map fun _ => false := by
      intro l; rw [List.getElem?_map]; cases l[i]? <;> rfl
    cases k <;> simp only [lost,lostOf]
    · rw [(through d2).2,keep_exact k2,(through (t := t2) d2).1]; exact flags
    · rw [(through d1).2,keep_exact k1,(through (t := t1) d1).1]; exact flags
    · rw [(through d3).2,keep_exact k3,(through (t := t3) d3).1]; exact flags
    · rw [(through d5).2,tags_,List.getElem?_replicate]
      have : s5.length = o.discarded_tags.val.length := congrArg List.length (through (t := t5) d5).1
      by_cases c : i < o.discarded_tags.val.length
      · simp [this,c]
      · simp [this,c]
    · rfl
  rw [start,comdats_] at result
  simpa [lostOf] using result

/-! ## All objects -/

inductive Through {σ α β : Type} (R : σ → α → β → σ → Prop) : σ → List α → List β → σ → Prop
  | nil {s} : Through R s [] [] s
  | cons {s t u x y l m} : R s x y t → Through R t l m u → Through R s (x::l) (y::m) u

theorem Through.snoc {σ α β : Type} {R : σ → α → β → σ → Prop} {s t u x y l m} (h : Through R s l m t) (one : R t x y u) :
    Through R s (l ++ [x]) (m ++ [y]) u := by
  induction h with
  | nil => exact .cons one .nil
  | cons a _ ih => exact .cons a (ih one)

theorem Through.length {σ α β : Type} {R : σ → α → β → σ → Prop} {s t l m} (h : Through R s l m t) : m.length = l.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

open Classical in
/-- What happens to one object, given who has a group already. Inactive ones aren't in the link. -/
def Settles (refused : hashbrown_1.set.HashSet String foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global → Str → Prop)
    (has : Str → Prop) (o : Object × Bool) (o' : Object) (has' : Str → Prop) : Prop :=
  if o.2 = true ∧ o.1.comdats.val ≠ [] then
    Each (Decides (refused o.1.rejected_comdats) o.1.imports.val.length o.1.globals.val.length o.1.tag_imports.val.length)
      (fun p => (lostOf o.1 p).map fun _ => false,has) o.1.comdats.val (lostOf o',has') ∧
    o' = {o.1 with code := o'.code, data := o'.data, defined_globals := o'.defined_globals, discarded_tags := o'.discarded_tags, custom := o'.custom}
  else o' = o.1 ∧ has' = has

theorem next_pair {l : Slice Object} {b : Slice Bool} {k : Nat} (size : b.val.length = l.val.length) {o z' nb}
    (run : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next_mut (core.iter.traits.iterator.IteratorSliceIterMut Object)
      (core.iter.traits.iterator.IteratorSliceIter Bool) ⟨⟨l,k⟩,⟨b,k⟩⟩ = ok (o,z',nb)) :
    (∃ x y, l.val[k]? = some x ∧ b.val[k]? = some y ∧ o = some (x,y) ∧ z' = ⟨⟨l,k+1⟩,⟨b,k+1⟩⟩ ∧
      ∀ later x' y', nb later (some (x',y')) = {later with fst := {later.fst with slice := later.fst.slice.setAtNat k x'}}) ∨
    l.val.length ≤ k ∧ o = none ∧ z' = ⟨⟨l,k⟩,⟨b,k⟩⟩ ∧ ∀ later, nb later none = later := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next_mut at run
  obtain ⟨⟨oa,a',ba⟩,first,run⟩ := bind_ok.mp run
  simp only [core.iter.traits.iterator.IteratorSliceIterMut,core.slice.iter.IteratorIterMut.next] at first
  by_cases lt : k < l.val.length
  · have lt' : k < l.len.val := lt
    simp only [lt',_root_.dite_true] at first
    have := same first
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl,rfl⟩ := this
    obtain ⟨⟨ob,b'⟩,second,run⟩ := bind_ok.mp run
    obtain ⟨sl,none_,some_⟩ := PartialLoop.next_element _ second
    cases ob with
    | none => have := (none_ rfl).1; simp only at this; omega
    | some y =>
      obtain ⟨at_,i_⟩ := some_ y rfl
      have := same run
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl,rfl,rfl⟩ := this
      refine .inl ⟨_,y,List.getElem?_eq_getElem lt,at_,rfl,?_,fun _ _ _ => rfl⟩
      obtain ⟨s',i'⟩ := b'
      simp only at sl i_
      rw [sl,i_]
  · have lt' : ¬k < l.len.val := lt
    simp only [lt',_root_.dite_false] at first
    have := same first
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl,rfl⟩ := this
    have := same run
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl,rfl⟩ := this
    exact .inr ⟨by omega,rfl,rfl,fun _ => rfl⟩

/-- **All objects in turn.** -/
theorem objects_exact {os os' : Slice Object} {active : Slice Bool} {selected selected'} {has refused} (sets : Sets has refused)
    (run : comdat.select_comdats os active selected = ok (os',selected')) (size : active.val.length = os.val.length)
    (after : ∀ o ∈ os.val, ∀ c ∈ o.comdats.val, ∀ e ∈ c.entries.val, After o.imports.val.length o.globals.val.length o.tag_imports.val.length e) :
    Through (Settles refused) (has selected) (os.val.zip active.val) os'.val (has selected') := by
  unfold comdat.select_comdats at run
  obtain ⟨⟨im,b0⟩,start,run⟩ := bind_ok.mp run
  have := same start
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨⟨it,b1⟩,zip_,run⟩ := bind_ok.mp run
  obtain ⟨⟨sel,back⟩,run_,run⟩ := bind_ok.mp run
  have := same run
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  have zip_ : it = ⟨⟨os,0⟩,⟨active,0⟩⟩ ∧ b1 = core.iter.adapters.zip.Zip.fst := by
    unfold core.iter.traits.iterator.Iterator.zip.trait_default_mut at zip_
    obtain ⟨b,into_,zip_⟩ := bind_ok.mp zip_
    have : b = ⟨active,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using into_
    subst this
    have := same zip_
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1.symm,this.2.symm⟩
  obtain ⟨rfl,rfl⟩ := zip_
  unfold comdat.select_comdats_loop at run_
  refine PartialLoop.returns (inv := fun x => ∃ k, k ≤ os.val.length ∧ x.1 = ⟨⟨os,k⟩,⟨active,k⟩⟩ ∧ ∃ made : List Object,
      Through (Settles refused) (has selected) ((os.val.zip active.val).take k) made (has x.2.2) ∧
      ∀ im, im.fst.slice.val.length = os.val.length → (x.2.1 im).fst.slice.val = made ++ im.fst.slice.val.drop k)
    (post := fun r => Through (Settles refused) (has selected) (os.val.zip active.val) r.2.fst.slice.val (has r.1)) ?_
    ⟨0,Nat.zero_le _,rfl,[],by simpa using Through.nil,fun im _ => by simp⟩ run_
  rintro ⟨it,back,sel⟩ r ⟨k,le,rfl,made,through,back_⟩ one
  simp only at through back_ one
  have made_ : made.length = k := by rw [through.length]; simp [size]; omega
  unfold comdat.select_comdats_loop.body at one
  obtain ⟨⟨o,it',nb⟩,next,one⟩ := bind_ok.mp one
  rcases next_pair size next with ⟨x,y,hx,hy,rfl,rfl,put⟩ | ⟨full,rfl,rfl,put⟩
  · have lt := (List.getElem?_eq_some_iff.mp hx).1
    -- What one object adds.
    suffices settles : ∃ x' sel', Settles refused (has sel) (x,y) x' (has sel') ∧
        r = ControlFlow.cont (⟨⟨os,k+1⟩,⟨active,k+1⟩⟩,(fun z => back (nb z (some (x',y)))),sel') by
      obtain ⟨x',sel',settles,rfl⟩ := settles
      refine ⟨k+1,lt,rfl,made ++ [x'],?_,fun im long => ?_⟩
      · rw [List.take_add_one]
        have : (os.val.zip active.val)[k]? = some (x,y) := by simp [List.getElem?_zip_eq_some,hx,hy]
        rw [this]
        exact through.snoc settles
      · simp only [put]
        rw [back_ _ (by simpa [Slice.setAtNat] using long)]
        have lt' : k < im.fst.slice.val.length := by omega
        have : (im.fst.slice.val.set k x').drop k = x' :: im.fst.slice.val.drop (k+1) := by
          rw [List.set_eq_take_append_cons_drop,ite_eq_left lt',List.drop_left' (by simp; omega)]
        simp only [Slice.setAtNat,Slice.from_val,List.append_assoc,this,List.cons_append,List.nil_append]
    simp only at one
    rcases tested one with ⟨on,one⟩ | ⟨off,one⟩
    · obtain ⟨b,empty_,one⟩ := bind_ok.mp one
      have empty_ : b = true ↔ x.comdats.val = [] := by
        rw [← same empty_]; simp [alloc.vec.Vec.is_empty]
      rcases tested one with ⟨e,one⟩ | ⟨e,one⟩
      · exact ⟨x,sel,by unfold Settles; rw [ite_eq_right (by simp [empty_.mp e])]; exact ⟨rfl,rfl⟩,(same one).symm⟩
      · obtain ⟨⟨x',sel'⟩,settle,one⟩ := bind_ok.mp one
        refine ⟨x',sel',?_,(same one).symm⟩
        unfold Settles
        rw [ite_eq_left ⟨on,fun c => e (empty_.mpr c)⟩]
        exact select_exact sets settle (after x (List.mem_of_getElem? hx))
    · exact ⟨x,sel,by unfold Settles; rw [ite_eq_right (by simp [off])]; exact ⟨rfl,rfl⟩,(same one).symm⟩
  · cases same one
    simp only [put]
    rw [back_ _ rfl,List.drop_eq_nil_of_le full,List.append_nil]
    rw [List.take_of_length_le (by simp; omega)] at through
    exact through

/-! ## What that means -/

def members (o : Object) (c : Comdat) : List Place := c.entries.val.map (place o.imports.val.length o.globals.val.length o.tag_imports.val.length)

/-- As compilers write them: a file has each group once, and each member is in one group. LLVM refuses other files. -/
structure Tidy (o : Object) : Prop where
  names : o.comdats.val.Pairwise (·.«name» ≠ ·.«name»)
  once : o.comdats.val.Pairwise fun c d => ∀ p ∈ members o c, p ∉ members o d

theorem decided {refused : Str → Prop} {n1 n2 n3 : Nat} (none_ : ∀ z, ¬refused z) {cs : List Comdat} :
    ∀ {f g : Place → Option Bool} {s t : Str → Prop}, Each (Decides refused n1 n2 n3) (f,s) cs (g,t) →
      (cs.Pairwise (·.«name» ≠ ·.«name»)) → (cs.Pairwise fun c d => ∀ p ∈ c.entries.val.map (place n1 n2 n3), p ∉ d.entries.val.map (place n1 n2 n3)) →
      (∀ y, t y ↔ s y ∨ ∃ d ∈ cs, d.«name» = y) ∧
      (∀ p : Place, p.1 ≠ .Custom → (∀ d ∈ cs, p ∉ d.entries.val.map (place n1 n2 n3)) → g p = f p) ∧
      ∀ c ∈ cs, ∀ p ∈ c.entries.val.map (place n1 n2 n3), p.1 ≠ .Custom → ∃ b, g p = some b ∧ (b = true ↔ s c.«name») := by
  induction cs with
  | nil => intro f g s t h _ _; cases h; exact ⟨by simp,fun _ _ _ => rfl,by simp⟩
  | cons c cs ih =>
    intro f g s t h names once
    cases h with
    | @cons _ mid _ _ _ one rest =>
    obtain ⟨m,u⟩ := mid
    obtain ⟨flags,has⟩ := one
    obtain ⟨n1_,n2_⟩ := List.pairwise_cons.mp names
    obtain ⟨o1,o2⟩ := List.pairwise_cons.mp once
    obtain ⟨a,b,d⟩ := ih rest n2_ o2
    simp only at has flags
    have has : ∀ y, u y ↔ s y ∨ y = c.«name» := by intro y; rw [has y]; simp [none_]
    refine ⟨fun y => ?_,fun p np no => ?_,fun e m p mp np => ?_⟩
    · rw [a y,has y]
      simp only [List.mem_cons,exists_eq_or_imp,or_assoc]
      rw [eq_comm (a := y)]
    · rw [b p np (fun d m => no d (List.mem_cons_of_mem _ m)),flags p np,ite_eq_right (no c (List.mem_cons_self ..))]
    · rcases List.mem_cons.mp m with rfl | m
      · rw [b p np (fun d m => o1 d m p mp),flags p np,ite_eq_left mp]
        exact ⟨_,rfl,by simp [none_]⟩
      · obtain ⟨w,e1,e2⟩ := d e m p mp np
        refine ⟨w,e1,e2.trans ?_⟩
        rw [has]
        exact or_iff_left (n1_ e m).symm

/-- An object that is in the link has a group. -/
def Has (x : Object × Bool) (z : Str) : Prop := x.2 = true ∧ ∃ d ∈ x.1.comdats.val, d.«name» = z

theorem settled {refused} (none_ : ∀ s z, ¬refused s z) {xs : List (Object × Bool)} : ∀ {ys s t}, Through (Settles refused) s xs ys t →
    (∀ x ∈ xs, Tidy x.1) → (∀ y, t y ↔ s y ∨ ∃ x ∈ xs, Has x y) ∧
      ∀ (j : Nat) o o', xs[j]? = some (o,true) → ys[j]? = some o' → ∀ c ∈ o.comdats.val, ∀ p ∈ members o c, p.1 ≠ .Custom →
        ∃ b, lostOf o' p = some b ∧ (b = true ↔ s c.«name» ∨ ∃ i < j, ∃ x, xs[i]? = some x ∧ Has x c.«name») := by
  induction xs with
  | nil => intro ys s t h _; cases h; exact ⟨by simp,by simp⟩
  | cons x xs ih =>
    intro ys s t h tidy
    cases h with
    | @cons _ mid _ _ o1 _ ys one rest =>
    obtain ⟨a,b⟩ := ih rest fun x m => tidy x (List.mem_cons_of_mem _ m)
    have first : (∀ y, mid y ↔ s y ∨ Has x y) ∧ (x.2 = true → ∀ c ∈ x.1.comdats.val, ∀ p ∈ members x.1 c, p.1 ≠ .Custom →
        ∃ b, lostOf o1 p = some b ∧ (b = true ↔ s c.«name»)) := by
      unfold Settles at one
      split at one
      · rename_i on
        obtain ⟨p,q,r⟩ := decided (none_ _) one.1 (tidy x (List.mem_cons_self ..)).names (tidy x (List.mem_cons_self ..)).once
        exact ⟨fun y => by rw [p y]; simp [Has,on.1],fun _ => r⟩
      · rename_i off
        obtain ⟨rfl,rfl⟩ := one
        refine ⟨fun y => ?_,fun on c m => ?_⟩
        · refine ⟨.inl,fun h => h.elim (fun x => x) ?_⟩
          rintro ⟨on,d,m,_⟩
          exact absurd ⟨on,List.ne_nil_of_mem m⟩ off
        · exact absurd ⟨on,List.ne_nil_of_mem m⟩ off
    refine ⟨fun y => ?_,fun j o o' hj hy c m p mp np => ?_⟩
    · rw [a y,first.1 y]
      simp only [List.mem_cons,exists_eq_or_imp,or_assoc]
    · cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hj hy
        subst hj hy
        obtain ⟨w,e1,e2⟩ := first.2 rfl c m p mp np
        exact ⟨w,e1,e2.trans (by simp)⟩
      | succ j =>
        obtain ⟨w,e1,e2⟩ := b j o o' (by simpa using hj) (by simpa using hy) c m p mp np
        refine ⟨w,e1,e2.trans ?_⟩
        rw [first.1,or_assoc]
        refine or_congr Iff.rfl ⟨?_,?_⟩
        · rintro (h | ⟨i,li,y,hi,h⟩)
          · exact ⟨0,by omega,x,rfl,h⟩
          · exact ⟨i+1,by omega,y,by simpa using hi,h⟩
        · rintro ⟨i,li,y,hi,h⟩
          cases i with
          | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at hi; subst hi; exact .inl h
          | succ i => exact .inr ⟨i,by omega,y,by simpa using hi,h⟩

/-- **An object loses a member of a COMDAT group exactly if an earlier object in the link has the group,** as in the Lean linker
(`Link.keeps`). -/
theorem groups_right {os os' : Slice Object} {active : Slice Bool} {selected selected'} {has refused} (sets : Sets has refused)
    (run : comdat.select_comdats os active selected = ok (os',selected')) (size : active.val.length = os.val.length)
    (after : ∀ o ∈ os.val, ∀ c ∈ o.comdats.val, ∀ e ∈ c.entries.val, After o.imports.val.length o.globals.val.length o.tag_imports.val.length e)
    (tidy : ∀ o ∈ os.val, Tidy o) (fresh : ∀ z, ¬has selected z) (native : ∀ s z, ¬refused s z) :
    os'.val.length = os.val.length ∧ ∀ (j : Nat) o o', os.val[j]? = some o → active.val[j]? = some true → os'.val[j]? = some o' →
      ∀ c ∈ o.comdats.val, ∀ p ∈ members o c, p.1 ≠ .Custom → ∃ b, lostOf o' p = some b ∧
        (b = true ↔ ∃ i < j, ∃ x, os.val[i]? = some x ∧ active.val[i]? = some true ∧ ∃ d ∈ x.comdats.val, d.«name» = c.«name») := by
  have through := objects_exact sets run size after
  refine ⟨by rw [through.length]; simp [size],fun j o o' ho on hy c m p mp np => ?_⟩
  obtain ⟨w,e1,e2⟩ := (settled native through fun x m => tidy x.1 (List.of_mem_zip m).1).2 j o o' (List.getElem?_zip_eq_some.mpr ⟨ho,on⟩) hy c m p mp np
  refine ⟨w,e1,e2.trans ?_⟩
  simp only [fresh,false_or]
  constructor
  · rintro ⟨i,li,⟨x,a⟩,hi,⟨rfl,h⟩⟩
    obtain ⟨hx,ha⟩ := List.getElem?_zip_eq_some.mp hi
    exact ⟨i,li,x,hx,ha,h⟩
  · rintro ⟨i,li,x,hx,ha,h⟩
    exact ⟨i,li,(x,true),List.getElem?_zip_eq_some.mpr ⟨hx,ha⟩,rfl,h⟩

#print axioms groups_right
end WasmGroups
