import WasmWinner

/-! Which object keeps each COMDAT group (`bald_wasm_resolution::comdat`): the first with the group, as in the Lean linker. This is
about functions, data, globals and tags. Custom sections in groups are left out. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_rounds.bald_wasm_resolution ParseRun
open bald_wasm_object.object (Object Chunk Comdat ComdatKind Custom)
namespace WasmGroups
open WasmWinner (Each index_slice index_mut_vec)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
-- The overflow modes differ in some steps.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

deriving instance DecidableEq for bald_wasm_object.object.ComdatKind

theorem index_mut_slice {α : Type} {v : Slice α} {i : Std.Usize} {x : α} {back} (h : Slice.index_mut_usize v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  obtain ⟨z,at_,got⟩ := bind_ok.mp h
  cases same got
  exact ⟨index_slice at_,fun w => Slice.set_val_eq ..⟩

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

/-- One mark of each chunk, and of each tag if tags have it. -/
def look {β : Type} (π : Chunk → β) (tag : Bool → Option β) (code data globals : List Chunk) (tags : List Bool) : Place → Option β
  | (.Function,i) => code[i]?.map π
  | (.Data,i) => data[i]?.map π
  | (.Global,i) => globals[i]?.map π
  | (.Tag,i) => tags[i]?.bind tag
  | (.Custom,_) => none

/-- Each member of a group gets the mark `val`. -/
theorem members_marked {β : Type} {π : Chunk → β} {tag : Bool → Option β} {val : β} {good : Place → Prop} {functions globals tags : Std.Usize} {kept : Bool} {es : Slice (ComdatKind × Std.U32)} {v v1 v2 v3 v4} {r}
    (run : comdat.mark_members_loop1_loop0 ⟨es,0⟩ v v1 v2 v3 v4 functions globals tags kept = ok r)
    (after : ∀ e ∈ es.val, After functions.val globals.val tags.val e) (chunk : ∀ c : Chunk, π {c with grouped := true, discarded := !kept} = val)
    (fits : ∀ p, good p → p.1 ≠ .Custom ∧ (p.1 = .Tag → tag (!kept) = some val)) :
    ∀ p : Place, good p → look π tag r.2.2.1.val r.2.2.2.1.val r.1.val r.2.1.val p =
      if p ∈ es.val.map (place functions.val globals.val tags.val) then some val else look π tag v2.val v3.val v.val v1.val p := by
  unfold comdat.mark_members_loop1_loop0 at run
  refine PartialLoop.returns (inv := fun x => x.1.slice = es ∧ ∀ p : Place, good p → look π tag x.2.2.2.1.val x.2.2.2.2.1.val x.2.1.val x.2.2.1.val p =
      if p ∈ (es.val.take x.1.i).map (place functions.val globals.val tags.val) then some val else look π tag v2.val v3.val v.val v1.val p)
    (post := fun r => ∀ p : Place, good p → look π tag r.2.2.1.val r.2.2.2.1.val r.1.val r.2.1.val p =
      if p ∈ es.val.map (place functions.val globals.val tags.val) then some val else look π tag v2.val v3.val v.val v1.val p)
    ?_ ⟨rfl,fun p _ => by simp⟩ run
  rintro ⟨it,w,w1,w2,w3,w4⟩ r ⟨rfl,sofar⟩ one
  simp only at sofar one
  unfold comdat.mark_members_loop1_loop0.body at one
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
    suffices step : ∃ u u1 u2 u3 u4, r = ControlFlow.cont (it',u,u1,u2,u3,u4) ∧ ∀ p : Place, good p →
        look π tag u2.val u3.val u.val u1.val p = if p = place functions.val globals.val tags.val e then some val else look π tag w2.val w3.val w.val w1.val p by
      obtain ⟨u,u1,u2,u3,u4,rfl,step⟩ := step
      refine ⟨slice_,fun p np => ?_⟩
      simp only [step p np,step_,List.take_add_one,at_,Option.toList_some,List.map_append,List.map_cons,List.map_nil,List.mem_append,
        List.mem_singleton,sofar p np]
      by_cases a : p = place functions.val globals.val tags.val e <;> by_cases b : p ∈ (it.slice.val.take it.i).map (place functions.val globals.val tags.val) <;> simp [a,b]
    obtain ⟨kind,index⟩ := e
    obtain ⟨n,cast,one⟩ := bind_ok.mp one
    have n_ : n.val = index.val := by rw [← same cast]; exact widened index
    have set_ : ∀ {l : List Chunk} {i j : Nat} {c : Chunk}, l[i]? = some c → ((l.set i {c with grouped := true, discarded := !kept})[j]?).map π =
        if j = i then some val else l[j]?.map π := by
      intro l i j c h
      rw [List.getElem?_set]
      have := (List.getElem?_eq_some_iff.mp h).1
      by_cases e : i = j
      · subst e; simp [this,chunk]
      · simp [e,Ne.symm e]
    cases kind with
    | Data =>
      obtain ⟨⟨c,back⟩,got,one⟩ := bind_ok.mp one
      obtain ⟨c1,marked,one⟩ := bind_ok.mp one
      obtain ⟨here,put⟩ := index_mut_vec got
      refine ⟨_,_,_,_,_,(same one).symm,fun p np => ?_⟩
      obtain ⟨k,j⟩ := p
      have c1_ : c1 = {c with grouped := true, discarded := !kept} := by rw [← same marked]; cases kept <;> rfl
      cases k <;> simp only [look,place,Prod.mk.injEq,reduceCtorEq,false_and,true_and,ite_false]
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
      cases k <;> simp only [look,place,Prod.mk.injEq,reduceCtorEq,false_and,true_and,ite_false]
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
      cases k <;> simp only [look,place,Prod.mk.injEq,reduceCtorEq,false_and,true_and,ite_false]
      rw [put,c1_,← n_,← m_]; exact set_ here
    | Tag =>
      obtain ⟨m,sub_,one⟩ := bind_ok.mp one
      have m_ := less (by first | exact .inl sub_ | exact .inr sub_) (by rw [n_]; exact within)
      obtain ⟨⟨c,back⟩,got,one⟩ := bind_ok.mp one
      obtain ⟨here,put⟩ := index_mut_vec got
      refine ⟨_,_,_,_,_,(same one).symm,fun p np => ?_⟩
      obtain ⟨k,j⟩ := p
      cases k <;> simp only [look,place,Prod.mk.injEq,reduceCtorEq,false_and,true_and,ite_false]
      rw [put,← n_,← m_,List.getElem?_set]
      have := (List.getElem?_eq_some_iff.mp here).1
      by_cases e : m.val = j
      · subst e; simp [this,(fits _ np).2 rfl]
      · simp [e,Ne.symm e]
    | Custom =>
      obtain ⟨⟨s,back⟩,_,one⟩ := bind_ok.mp one
      obtain ⟨s1,_,one⟩ := bind_ok.mp one
      refine ⟨_,_,_,_,_,(same one).symm,fun p np => ?_⟩
      rw [ite_eq_right]
      rintro rfl
      exact (fits _ np).1 rfl

theorem lost_look {code data globals : List Chunk} {tags : List Bool} : lost code data globals tags = look (·.discarded) some code data globals tags := by
  funext ⟨k,i⟩; cases k <;> simp [lost,look]

/-- Each member of a group gets the decision about it. -/
theorem members_exact {functions globals tags : Std.Usize} {kept : Bool} {es : Slice (ComdatKind × Std.U32)} {v v1 v2 v3 v4} {r}
    (run : comdat.mark_members_loop1_loop0 ⟨es,0⟩ v v1 v2 v3 v4 functions globals tags kept = ok r)
    (after : ∀ e ∈ es.val, After functions.val globals.val tags.val e) :
    ∀ p : Place, p.1 ≠ .Custom → lost r.2.2.1.val r.2.2.2.1.val r.1.val r.2.1.val p =
      if p ∈ es.val.map (place functions.val globals.val tags.val) then some !kept else lost v2.val v3.val v.val v1.val p := by
  rw [lost_look,lost_look]
  exact members_marked (good := fun p => p.1 ≠ .Custom) run after (fun _ => rfl) fun _ h => ⟨h,fun _ => rfl⟩

/-- Whether a function, a segment or a global is in a group. Bald keeps no such mark for tags. -/
def inGroup (code data globals : List Chunk) : Place → Option Bool := look (·.grouped) (fun _ => none) code data globals []

theorem inGroup_look {code data globals : List Chunk} {tags : List Bool} : look (·.grouped) (fun _ => none) code data globals tags = inGroup code data globals := by
  funext ⟨k,i⟩; cases k <;> simp [inGroup,look]

/-- Each member of a group is marked as one. -/
theorem members_grouped {functions globals tags : Std.Usize} {kept : Bool} {es : Slice (ComdatKind × Std.U32)} {v v1 v2 v3 v4} {r}
    (run : comdat.mark_members_loop1_loop0 ⟨es,0⟩ v v1 v2 v3 v4 functions globals tags kept = ok r)
    (after : ∀ e ∈ es.val, After functions.val globals.val tags.val e) :
    ∀ p : Place, p.1 ≠ .Custom ∧ p.1 ≠ .Tag → inGroup r.2.2.1.val r.2.2.2.1.val r.1.val p =
      if p ∈ es.val.map (place functions.val globals.val tags.val) then some true else inGroup v2.val v3.val v.val p := by
  rw [← inGroup_look (tags := r.2.1.val),← inGroup_look (tags := v1.val)]
  exact members_marked run after (fun _ => rfl) fun _ h => ⟨h.1,fun e => absurd e h.2⟩

/-! ## What an object discards -/

/-- Code generation has rejected none of an object's groups. The set for that is empty without bitcode. -/
def Unrejected (s : hashbrown_1.set.HashSet String foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global) : Prop :=
  ∀ z b, hashbrown_1.set.HashSet.contains alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
    foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
    Str.Insts.CoreHashHash (equivalent.Equivalent.Blanket Str.Insts.CoreCmpEq alloc.string.String.Insts.CoreBorrowBorrowStr) s z = ok b → b = false

/-- What Bald's sets of names have to do. -/
structure Sets (has : hashbrown_1.set.HashSet Str foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global → Str → Prop) : Prop where
  insert : ∀ {s z b s'}, hashbrown_1.set.HashSet.insert (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq) (Shared0T.Insts.CoreHashHash Str.Insts.CoreHashHash)
    foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
    s z = ok (b,s') → (b = true ↔ ¬has s z) ∧ ∀ y, has s' y ↔ has s y ∨ y = z

/-- The members of a group get what was decided about it. -/
def Marks (functions globals tags : Nat) (s : Place → Option Bool) (c : Comdat) (t : Place → Option Bool) : Prop :=
  ∀ p : Place, p.1 ≠ .Custom → t p = if p ∈ c.entries.val.map (place functions globals tags) then some c.discarded else s p

theorem marks_exact {functions globals tags : Std.Usize} {cs : Slice Comdat} {v v1 v2 v3 v4} {r}
    (run : comdat.mark_members_loop1 ⟨cs,0⟩ v v1 v2 v3 v4 functions globals tags = ok r)
    (after : ∀ c ∈ cs.val, ∀ e ∈ c.entries.val, After functions.val globals.val tags.val e) :
    Each (Marks functions.val globals.val tags.val) (lost v2.val v3.val v.val v1.val) cs.val (lost r.2.2.1.val r.2.2.2.1.val r.1.val r.2.1.val) := by
  unfold comdat.mark_members_loop1 at run
  refine PartialLoop.returns (inv := fun x => x.1.slice = cs ∧ Each (Marks functions.val globals.val tags.val)
      (lost v2.val v3.val v.val v1.val) (cs.val.take x.1.i) (lost x.2.2.2.1.val x.2.2.2.2.1.val x.2.1.val x.2.2.1.val))
    (post := fun r => Each (Marks functions.val globals.val tags.val) (lost v2.val v3.val v.val v1.val) cs.val
      (lost r.2.2.1.val r.2.2.2.1.val r.1.val r.2.1.val)) ?_ ⟨rfl,by simpa using Each.nil⟩ run
  rintro ⟨it,w,w1,w2,w3,w4⟩ r ⟨rfl,sofar⟩ one
  simp only at sofar one
  unfold comdat.mark_members_loop1.body at one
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
    refine sofar.snoc fun p np => ?_
    refine (members_exact members (by rw [entries_]; exact after c (List.mem_of_getElem? at_)) p np).trans ?_
    rw [entries_]; simp

/-- The members of all groups are marked as such. -/
theorem marks_grouped {functions globals tags : Std.Usize} {cs : Slice Comdat} {v v1 v2 v3 v4} {r}
    (run : comdat.mark_members_loop1 ⟨cs,0⟩ v v1 v2 v3 v4 functions globals tags = ok r)
    (after : ∀ c ∈ cs.val, ∀ e ∈ c.entries.val, After functions.val globals.val tags.val e) (p : Place) (np : p.1 ≠ .Custom ∧ p.1 ≠ .Tag) :
    ((∃ c ∈ cs.val, p ∈ c.entries.val.map (place functions.val globals.val tags.val)) → inGroup r.2.2.1.val r.2.2.2.1.val r.1.val p = some true) ∧
      ((∀ c ∈ cs.val, p ∉ c.entries.val.map (place functions.val globals.val tags.val)) → inGroup r.2.2.1.val r.2.2.2.1.val r.1.val p = inGroup v2.val v3.val v.val p) := by
  unfold comdat.mark_members_loop1 at run
  let In (l : List Comdat) : Prop := ∃ c ∈ l, p ∈ c.entries.val.map (place functions.val globals.val tags.val)
  suffices h : (In cs.val → inGroup r.2.2.1.val r.2.2.2.1.val r.1.val p = some true) ∧ (¬In cs.val → inGroup r.2.2.1.val r.2.2.2.1.val r.1.val p = inGroup v2.val v3.val v.val p) from
    ⟨h.1,fun no => h.2 fun ⟨c,m,mp⟩ => no c m mp⟩
  refine PartialLoop.returns (inv := fun x => x.1.slice = cs ∧ (In (cs.val.take x.1.i) → inGroup x.2.2.2.1.val x.2.2.2.2.1.val x.2.1.val p = some true) ∧
      (¬In (cs.val.take x.1.i) → inGroup x.2.2.2.1.val x.2.2.2.2.1.val x.2.1.val p = inGroup v2.val v3.val v.val p))
    (post := fun r => (In cs.val → inGroup r.2.2.1.val r.2.2.2.1.val r.1.val p = some true) ∧
      (¬In cs.val → inGroup r.2.2.1.val r.2.2.2.1.val r.1.val p = inGroup v2.val v3.val v.val p)) ?_ ⟨rfl,by simp [In],by simp⟩ run
  rintro ⟨it,w,w1,w2,w3,w4⟩ r ⟨rfl,yes,no⟩ one
  simp only at yes no one
  unfold comdat.mark_members_loop1.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases o with
  | none =>
    cases same one
    rw [List.take_of_length_le (none_ rfl).1] at yes no
    exact ⟨yes,no⟩
  | some c =>
    obtain ⟨at_,step_⟩ := some_ c rfl
    obtain ⟨it2,into_,one⟩ := bind_ok.mp one
    have into_ : it2 = ⟨alloc.vec.Vec.deref c.entries,0⟩ := by
      have : core.slice.Slice.iter (alloc.vec.Vec.deref c.entries) = ok it2 := by simpa [alloc.vec.IntoIteratorSharedVec.into_iter] using into_
      exact (same this).symm
    subst into_
    obtain ⟨⟨u,u1,u2,u3,u4⟩,members,one⟩ := bind_ok.mp one
    cases same one
    have entries_ : (alloc.vec.Vec.deref c.entries).val = c.entries.val := by simp [alloc.vec.Vec.deref]
    have here := members_grouped members (by rw [entries_]; exact after c (List.mem_of_getElem? at_)) p np
    rw [entries_] at here
    have more : In (it.slice.val.take it'.i) ↔ In (it.slice.val.take it.i) ∨ p ∈ c.entries.val.map (place functions.val globals.val tags.val) := by
      simp only [In,step_,List.take_add_one,at_,Option.toList_some,List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
    refine ⟨slice_,fun h => ?_,fun h => ?_⟩
    · simp only at h ⊢
      rw [here]
      split
      · rfl
      · rename_i out; exact yes ((more.mp h).resolve_right out)
    · simp only at h ⊢
      rw [here,ite_eq_right fun m => h (more.mpr (.inr m))]
      exact no fun m => h (more.mpr (.inl m))

def groupedOf (o : Object) : Place → Option Bool := inGroup o.code.val o.data.val o.defined_globals.val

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

def members (o : Object) (c : Comdat) : List Place := c.entries.val.map (place o.imports.val.length o.globals.val.length o.tag_imports.val.length)

/-- What the object discards apart from its groups. -/
def Same (o o' : Object) : Prop :=
  o' = {o with comdats := o'.comdats, code := o'.code, data := o'.data, defined_globals := o'.defined_globals, discarded_tags := o'.discarded_tags, custom := o'.custom}

/-- At first nothing is lost, and then the members of each group in turn are marked. -/
theorem mark_exact {o o' : Object} (run : comdat.mark_members o = ok o')
    (after : ∀ c ∈ o.comdats.val, ∀ e ∈ c.entries.val, After o.imports.val.length o.globals.val.length o.tag_imports.val.length e) :
    Each (Marks o.imports.val.length o.globals.val.length o.tag_imports.val.length) (fun p => (lostOf o p).map fun _ => false) o.comdats.val (lostOf o') ∧
    Same o o' ∧ o'.comdats = o.comdats ∧ ∀ p : Place, p.1 ≠ .Custom ∧ p.1 ≠ .Tag →
      ((∃ c ∈ o.comdats.val, p ∈ members o c) → groupedOf o' p = some true) ∧ ((∀ c ∈ o.comdats.val, p ∉ members o c) → groupedOf o' p = groupedOf o p) := by
  unfold comdat.mark_members at run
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
  obtain ⟨⟨u,u1,u2,u3,u4⟩,groups,run⟩ := bind_ok.mp run
  cases same run
  have into_ : it1 = ⟨alloc.vec.Vec.deref o.comdats,0⟩ := by
    have : core.slice.Slice.iter (alloc.vec.Vec.deref o.comdats) = ok it1 := by simpa [alloc.vec.IntoIteratorSharedVec.into_iter] using into_
    exact (same this).symm
  subst into_
  have comdats_ : (alloc.vec.Vec.deref o.comdats).val = o.comdats.val := by simp [alloc.vec.Vec.deref]
  have result := marks_exact groups (by rw [comdats_]; simpa using after)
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
  refine ⟨by simpa [lostOf] using result,rfl,rfl,fun p np => ?_⟩
  have grouped_ := marks_grouped groups (by rw [comdats_]; simpa using after) p np
  have same_ : inGroup (b1 t1).val (b2 t2).val (b3 t3).val p = groupedOf o p := by
    obtain ⟨k,i⟩ := p
    have flags : ∀ {l : List Chunk}, ((l.map whole)[i]?).map (·.grouped) = l[i]?.map (·.grouped) := by
      intro l; rw [List.getElem?_map]; cases l[i]? <;> rfl
    cases k <;> simp only [inGroup,groupedOf]
    · rw [(through d2).2,keep_exact k2,(through (t := t2) d2).1]; exact flags
    · rw [(through d1).2,keep_exact k1,(through (t := t1) d1).1]; exact flags
    · rw [(through d3).2,keep_exact k3,(through (t := t3) d3).1]; exact flags
    all_goals simp at np
  rw [comdats_,same_] at grouped_
  simpa [groupedOf,members] using grouped_

/-! ## What an object keeps -/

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
/-- An object discards a group that another one has already. The state is who has a group. -/
def Chooses (s : Str → Prop) (c c' : Comdat) (t : Str → Prop) : Prop :=
  c' = {c with discarded := decide (s c.«name»)} ∧ ∀ y, t y ↔ s y ∨ y = c.«name»

theorem choose_exact {gs gs' : Slice Comdat} {rejected selected selected' b} {has} (sets : Sets has) (none_ : Unrejected rejected)
    (run : comdat.select gs rejected selected = ok (b,gs',selected')) :
    Through Chooses (has selected) gs.val gs'.val (has selected') ∧ (b = false → gs' = gs) := by
  unfold comdat.select at run
  obtain ⟨⟨it,back⟩,start,run⟩ := bind_ok.mp run
  have := same start
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨⟨sel,ch,im⟩,run_,run⟩ := bind_ok.mp run
  have := same run
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl,rfl⟩ := this
  unfold comdat.select_loop at run_
  suffices h : Through Chooses (has selected) gs.val im.slice.val (has sel) ∧ (ch = false → im.slice.val = gs.val) from
    ⟨h.1,fun e => (Slice.eq_iff ..).mpr (h.2 e)⟩
  refine PartialLoop.returns (inv := fun x => ∃ k, k ≤ gs.val.length ∧ x.1 = ⟨gs,k⟩ ∧ ∃ made : List Comdat,
      Through Chooses (has selected) (gs.val.take k) made (has x.2.2.1) ∧ (x.2.2.2 = false → made = gs.val.take k) ∧
      ∀ im, im.slice.val.length = gs.val.length → (x.2.1 im).slice.val = made ++ im.slice.val.drop k)
    (post := fun r => Through Chooses (has selected) gs.val r.2.2.slice.val (has r.1) ∧ (r.2.1 = false → r.2.2.slice.val = gs.val)) ?_
    ⟨0,Nat.zero_le _,rfl,[],by simpa using Through.nil,by simp,fun im _ => by simp⟩ run_
  rintro ⟨it,back,sel,ch⟩ r ⟨k,le,rfl,made,through,quiet,back_⟩ one
  simp only at through quiet back_ one
  have made_ : made.length = k := by rw [through.length]; simp; omega
  unfold comdat.select_loop.body core.slice.iter.IteratorIterMut.next at one
  by_cases lt : k < gs.val.length
  · have lt' : k < gs.len.val := lt
    simp only [lt',_root_.dite_true] at one
    obtain ⟨⟨o,it',nb⟩,first,one⟩ := bind_ok.mp one
    have := same first
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl,rfl⟩ := this
    have hk : gs.val[k]? = some gs.val[k] := List.getElem?_eq_getElem lt
    generalize hc : gs.val[k] = c at hk
    have hc' : gs[k] = c := hc
    simp only [hc'] at one
    obtain ⟨b,no,one⟩ := bind_ok.mp one
    cases none_ _ _ no
    simp only [Bool.false_eq_true,ite_false] at one
    obtain ⟨⟨sel',gone,b1⟩,taken,one⟩ := bind_ok.mp one
    obtain ⟨⟨fresh,s2⟩,put,taken⟩ := bind_ok.mp taken
    have := same taken
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl,rfl⟩ := this
    obtain ⟨p,q⟩ := sets.insert put
    -- What one group adds.
    suffices settles : ∃ c' ch', Chooses (has sel) c c' (has s2) ∧ (ch' = false → ch = false ∧ c' = c) ∧
        r = ControlFlow.cont (⟨gs,k+1⟩,(fun im => back {im with slice := im.slice.setAtNat k c'}),s2,ch') by
      obtain ⟨c',ch',settles,quiet',rfl⟩ := settles
      refine ⟨k+1,lt,rfl,made ++ [c'],?_,fun e => ?_,fun im long => ?_⟩
      · rw [List.take_add_one,hk]
        exact through.snoc settles
      · obtain ⟨a,rfl⟩ := quiet' e
        rw [quiet a,List.take_add_one,hk]; rfl
      · simp only
        rw [back_ _ (by simpa [Slice.setAtNat] using long)]
        have lt' : k < im.slice.val.length := by omega
        have : (im.slice.val.set k c').drop k = c' :: im.slice.val.drop (k+1) := by
          rw [List.set_eq_take_append_cons_drop,ite_eq_left lt',List.drop_left' (by simp; omega)]
        simp only [Slice.setAtNat,Slice.from_val,List.append_assoc,this,List.cons_append,List.nil_append]
    have flag : (!fresh) = @decide (has sel c.«name») (Classical.propDecidable _) := by
      classical
      rw [Bool.eq_iff_iff,decide_eq_true_eq]
      cases fresh <;> simp at p ⊢ <;> tauto
    rcases tested one with ⟨y,one⟩ | ⟨n,one⟩
    · refine ⟨_,true,⟨?_,q⟩,by simp,(same one).symm⟩
      simp [flag]
    · refine ⟨c,ch,⟨?_,q⟩,fun e => ⟨e,rfl⟩,(same one).symm⟩
      have : c.discarded = !fresh := by cases h : c.discarded <;> cases fresh <;> simp_all
      rw [← flag,← this]
  · have lt' : ¬k < gs.len.val := lt
    simp only [lt',_root_.dite_false] at one
    obtain ⟨⟨o,it',nb⟩,first,one⟩ := bind_ok.mp one
    have := same first
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl,rfl⟩ := this
    cases same one
    have full : gs.val.length ≤ k := by omega
    simp only
    rw [back_ _ rfl,List.drop_eq_nil_of_le full,List.append_nil]
    rw [List.take_of_length_le full] at through quiet
    exact ⟨through,quiet⟩

/-! ## One object -/

/-- As compilers write them: a file has each group once, and each member is in one group. LLVM refuses other files. The parser checks
`after`. -/
structure Tidy (o : Object) : Prop where
  names : o.comdats.val.Pairwise (·.«name» ≠ ·.«name»)
  once : o.comdats.val.Pairwise fun c d => ∀ p ∈ members o c, p ∉ members o d
  after : ∀ c ∈ o.comdats.val, ∀ e ∈ c.entries.val, After o.imports.val.length o.globals.val.length o.tag_imports.val.length e
  unrejected : Unrejected o.rejected_comdats

/-- The members of each group say what was decided about it, and nothing else is lost. -/
structure Marked (o : Object) : Prop where
  lost : ∀ c ∈ o.comdats.val, ∀ p ∈ members o c, p.1 ≠ .Custom → lostOf o p = some c.discarded
  rest : o.comdats.val ≠ [] → ∀ p : Place, p.1 ≠ .Custom → (∀ c ∈ o.comdats.val, p ∉ members o c) → lostOf o p ≠ some true
  grouped : ∀ c ∈ o.comdats.val, ∀ p ∈ members o c, p.1 ≠ .Custom ∧ p.1 ≠ .Tag → groupedOf o p = some true

/-- What is in no group is not marked as if it were. -/
def Alone (o o' : Object) : Prop :=
  ∀ p : Place, p.1 ≠ .Custom ∧ p.1 ≠ .Tag → (∀ c ∈ o.comdats.val, p ∉ members o c) → groupedOf o' p = groupedOf o p

theorem marked {n1 n2 n3 : Nat} {cs : List Comdat} : ∀ {f g : Place → Option Bool}, Each (Marks n1 n2 n3) f cs g →
    (cs.Pairwise fun c d => ∀ p ∈ c.entries.val.map (place n1 n2 n3), p ∉ d.entries.val.map (place n1 n2 n3)) →
      (∀ p : Place, p.1 ≠ .Custom → (∀ d ∈ cs, p ∉ d.entries.val.map (place n1 n2 n3)) → g p = f p) ∧
      ∀ c ∈ cs, ∀ p ∈ c.entries.val.map (place n1 n2 n3), p.1 ≠ .Custom → g p = some c.discarded := by
  induction cs with
  | nil => intro f g h _; cases h; exact ⟨fun _ _ _ => rfl,by simp⟩
  | cons c cs ih =>
    intro f g h once
    cases h with
    | cons one rest =>
    obtain ⟨o1,o2⟩ := List.pairwise_cons.mp once
    obtain ⟨b,d⟩ := ih rest o2
    refine ⟨fun p np no => ?_,fun e m p mp np => ?_⟩
    · rw [b p np (fun d m => no d (List.mem_cons_of_mem _ m)),one p np,ite_eq_right (no c (List.mem_cons_self ..))]
    · rcases List.mem_cons.mp m with rfl | m
      · rw [b p np (fun d m => o1 d m p mp),one p np,ite_eq_left mp]
      · exact d e m p mp np

open Classical in
theorem chosen {cs : List Comdat} : ∀ {ds s t}, Through Chooses s cs ds t → cs.Pairwise (·.«name» ≠ ·.«name») →
    (∀ y, t y ↔ s y ∨ ∃ d ∈ cs, d.«name» = y) ∧ ds = cs.map fun c => {c with discarded := decide (s c.«name»)} := by
  induction cs with
  | nil => intro ds s t h _; cases h; exact ⟨by simp,rfl⟩
  | cons c cs ih =>
    intro ds s t h names
    cases h with
    | cons one rest =>
    obtain ⟨n1,n2⟩ := List.pairwise_cons.mp names
    obtain ⟨rfl,has⟩ := one
    obtain ⟨a,rfl⟩ := ih rest n2
    refine ⟨fun y => ?_,?_⟩
    · rw [a y,has y]
      simp only [List.mem_cons,exists_eq_or_imp,or_assoc]
      rw [eq_comm (a := y)]
    · simp only [List.map_cons,List.cons.injEq,true_and]
      refine List.map_congr_left fun d m => ?_
      have : (_ : Prop) = _ := propext ((has d.«name»).trans (or_iff_left (n1 d m).symm))
      rw [this]

open Classical in
/-- An object takes the groups that nobody has. -/
structure Takes (s : Str → Prop) (o o' : Object) (t : Str → Prop) : Prop where
  has : ∀ y, t y ↔ s y ∨ ∃ d ∈ o.comdats.val, d.«name» = y
  same_ : Same o o'
  groups : o'.comdats.val = o.comdats.val.map fun c => {c with discarded := decide (s c.«name»)}
  marked : Marked o'
  there : ∀ p : Place, p.1 ≠ .Custom → (lostOf o p).isSome = true → (lostOf o' p).isSome = true
  alone : Alone o o'

theorem Same.members {o o' : Object} (h : Same o o') (c : Comdat) : members o' c = members o c := by rw [h]; rfl

/-- The groups are decided on and the members are marked. -/
theorem taken {o o1 o' : Object} {v : alloc.vec.Vec Comdat} {s gs : Slice Comdat} {rejected selected selected' b} {has} (sets : Sets has) (tidy : Tidy o)
    (none_ : rejected = o.rejected_comdats) (run : comdat.select s rejected selected = ok (b,gs,selected')) (s_ : s.val = o.comdats.val) (v_ : v.val = gs.val)
    (o1_ : o1 = {o with comdats := v}) (mark : comdat.mark_members o1 = ok o') : Takes (has selected) o o' (has selected') := by
  classical
  obtain ⟨through,_⟩ := choose_exact sets (none_ ▸ tidy.unrejected) run
  rw [s_] at through
  obtain ⟨a,d⟩ := chosen through tidy.names
  have d : o1.comdats.val = o.comdats.val.map (fun c => {c with discarded := decide (has selected c.«name»)}) := by rw [o1_]; exact v_.trans d
  have members_ : ∀ c b, members o1 {c with discarded := b} = members o c := by intro c b; rw [o1_]; rfl
  have after : ∀ c ∈ o1.comdats.val, ∀ e ∈ c.entries.val, After o1.imports.val.length o1.globals.val.length o1.tag_imports.val.length e := by
    intro c m
    rw [d] at m
    obtain ⟨d,there,rfl⟩ := List.mem_map.mp m
    rw [o1_]; exact tidy.after d there
  obtain ⟨marks,same_,groups_,flagged⟩ := mark_exact mark after
  have once : o1.comdats.val.Pairwise fun c d => ∀ p ∈ members o1 c, p ∉ members o1 d := by
    rw [d,List.pairwise_map]
    exact tidy.once.imp fun {a b} h => by rw [members_,members_]; exact h
  have same' : Same o o' := by rw [same_,o1_]; rfl
  refine ⟨a,same',by rw [groups_]; exact d,⟨fun c m p mp np => ?_,fun _ p np no => ?_,fun c m p mp np => ?_⟩,fun p np is_ => ?_,fun p np no => ?_⟩
  · rw [groups_] at m
    rw [same_.members] at mp
    exact (marked marks once).2 c m p mp np
  · rw [groups_] at no
    rw [(marked marks once).1 p np fun c m => by have := no c m; rw [same_.members] at this; exact this]
    cases lostOf o1 p <;> simp
  · rw [groups_] at m
    rw [same_.members] at mp
    exact (flagged p np).1 ⟨c,m,mp⟩
  · by_cases mem : ∃ c ∈ o1.comdats.val, p ∈ members o1 c
    · obtain ⟨c,m,mp⟩ := mem
      rw [(marked marks once).2 c m p mp np]; rfl
    · rw [(marked marks once).1 p np fun c m mp => mem ⟨c,m,mp⟩]
      rw [o1_]; simpa [lostOf] using is_
  · rw [(flagged p np).2 fun c m mp => ?_]
    · rw [o1_]; rfl
    · rw [d] at m
      obtain ⟨e,there,rfl⟩ := List.mem_map.mp m
      exact no e there (by rwa [members_] at mp)

/-! ## All objects -/

/-- The object with number `i` is next. Inactive ones aren't in the link. -/
def Next (active : List Bool) (s : List Object × (Str → Prop)) (i : Nat) (t : List Object × (Str → Prop)) : Prop :=
  if active[i]? = some true then ∃ o o', s.1[i]? = some o ∧ t.1 = s.1.set i o' ∧ Takes s.2 o o' t.2 else t = s

/-- An object that is in the link has a group. -/
def Has (active : List Bool) (os : List Object) (i : Nat) (z : Str) : Prop := active[i]? = some true ∧ ∃ x, os[i]? = some x ∧ ∃ d ∈ x.comdats.val, d.«name» = z

/-- What becomes of the objects when they are asked in some order. -/
structure Settled (active : List Bool) (os os' : List Object) (order : List Nat) : Prop where
  length : os'.length = os.length
  object : ∀ {k i : Nat} {o' : Object}, order[k]? = some i → active[i]? = some true → os'[i]? = some o' → ∃ o, os[i]? = some o ∧ Same o o' ∧ Marked o' ∧
    (∀ p : Place, p.1 ≠ .Custom → (lostOf o p).isSome = true → (lostOf o' p).isSome = true) ∧ Alone o o' ∧
    ∃ f : Str → Bool, o'.comdats.val = (o.comdats.val.map fun c => {c with discarded := f c.«name»}) ∧
      ∀ c ∈ o.comdats.val, (f c.«name» = true ↔ ∃ k' < k, ∃ j, order[k']? = some j ∧ Has active os j c.«name»)

theorem settled {active : List Bool} {l : List Nat} : ∀ {os os' : List Object} {s t : Str → Prop}, Each (Next active) (os,s) l (os',t) → l.Nodup →
    os'.length = os.length ∧ (∀ i, i ∉ l ∨ active[i]? ≠ some true → os'[i]? = os[i]?) ∧ ∀ (k i : Nat) (o' : Object), l[k]? = some i → active[i]? = some true →
      os'[i]? = some o' → ∃ o, os[i]? = some o ∧ Same o o' ∧ Marked o' ∧
        (∀ p : Place, p.1 ≠ .Custom → (lostOf o p).isSome = true → (lostOf o' p).isSome = true) ∧ Alone o o' ∧ ∃ f : Str → Bool, o'.comdats.val = (o.comdats.val.map fun c => {c with discarded := f c.«name»}) ∧
        ∀ c ∈ o.comdats.val, (f c.«name» = true ↔ s c.«name» ∨ ∃ k' < k, ∃ j, l[k']? = some j ∧ Has active os j c.«name») := by
  classical
  induction l with
  | nil => intro os os' s t h _; cases h; exact ⟨rfl,fun _ _ => rfl,by simp⟩
  | cons i l ih =>
    intro os os' s t h once
    cases h with
    | @cons _ mid _ _ _ one rest =>
    obtain ⟨ms,u⟩ := mid
    obtain ⟨n1,n2⟩ := List.nodup_cons.mp once
    obtain ⟨a,b,c⟩ := ih rest n2
    -- The first object changes neither the others nor which groups they have.
    have first : ms.length = os.length ∧ (∀ j, j ≠ i ∨ active[j]? ≠ some true → ms[j]? = os[j]?) ∧ (∀ y, u y ↔ s y ∨ Has active os i y) := by
      unfold Next at one
      split at one
      · rename_i on
        obtain ⟨o,o',at_,e,takes⟩ := one
        simp only at e at_ takes
        subst e
        refine ⟨by simp,fun j n => ?_,fun y => ?_⟩
        · rw [List.getElem?_set,ite_eq_right]
          rintro rfl
          exact n.elim (fun n => n rfl) fun n => n on
        · rw [takes.has y]; simp [Has,on,at_]
      · rename_i off
        cases one
        exact ⟨rfl,fun _ _ => rfl,fun y => by simp [Has,off]⟩
    refine ⟨a.trans first.1,fun j n => ?_,fun k j o' hj on ho' => ?_⟩
    · rw [b j (n.imp (fun n m => n (List.mem_cons_of_mem _ m)) fun n => n)]
      exact first.2.1 j (n.imp (fun n e => n (e ▸ List.mem_cons_self ..)) fun n => n)
    · cases k with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hj
        subst hj
        unfold Next at one
        rw [ite_eq_left on] at one
        obtain ⟨o,o1,at_,e,takes⟩ := one
        simp only at e at_ takes
        rw [b i (.inl n1),e,List.getElem?_set,ite_eq_left rfl,ite_eq_left (List.getElem?_eq_some_iff.mp at_).1] at ho'
        cases ho'
        exact ⟨o,at_,takes.same_,takes.marked,takes.there,takes.alone,fun z => decide (s z),takes.groups,fun c _ => by simp⟩
      | succ k =>
        have hj' : l[k]? = some j := by simpa using hj
        have ne : j ≠ i := by rintro rfl; exact n1 (List.mem_of_getElem? hj')
        obtain ⟨o,ho,same_,marked_,there_,alone_,f,f1,f2⟩ := c k j o' hj' on ho'
        rw [first.2.1 j (.inl ne)] at ho
        refine ⟨o,ho,same_,marked_,there_,alone_,f,f1,fun c m => (f2 c m).trans ?_⟩
        rw [first.2.2,or_assoc]
        refine or_congr Iff.rfl ⟨?_,?_⟩
        · rintro (h | ⟨k',lk,j',hj',h,x,hx,d⟩)
          · exact ⟨0,by omega,i,rfl,h⟩
          · have : j' ≠ i := by rintro rfl; exact n1 (List.mem_of_getElem? hj')
            exact ⟨k'+1,by omega,j',by simpa using hj',h,x,by rw [← first.2.1 j' (.inl this)]; exact hx,d⟩
        · rintro ⟨k',lk,j',hj',h,x,hx,d⟩
          cases k' with
          | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at hj'; subst hj'; exact .inl ⟨h,x,hx,d⟩
          | succ k' =>
            have hj' : l[k']? = some j' := by simpa using hj'
            have : j' ≠ i := by rintro rfl; exact n1 (List.mem_of_getElem? hj')
            exact .inr ⟨k',by omega,j',hj',h,x,by rw [first.2.1 j' (.inl this)]; exact hx,d⟩

theorem next_pair {β : Type} {l : Slice Object} {b : Slice β} {k : Nat} (size : b.val.length = l.val.length) {o z' nb}
    (run : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next_mut (core.iter.traits.iterator.IteratorSliceIterMut Object)
      (core.iter.traits.iterator.IteratorSliceIter β) ⟨⟨l,k⟩,⟨b,k⟩⟩ = ok (o,z',nb)) :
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

theorem set_made {α : Type} {made l : List α} {k : Nat} {x : α} (size : made.length = k) (lt : k < l.length) :
    (made ++ l.drop k).set k x = (made ++ [x]) ++ l.drop (k+1) := by
  subst size
  rw [List.set_append_right _ _ (Nat.le_refl _),Nat.sub_self,List.drop_eq_getElem_cons lt,List.set_cons_zero,List.append_assoc]
  rfl

theorem set_there {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) : l.set k x = l := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self lt

theorem at_made {α : Type} {made l : List α} {k : Nat} (size : made.length = k) : (made ++ l.drop k)[k]? = l[k]? := by
  subst size
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_drop,Nat.add_zero]

/-- **All objects in turn.** -/
theorem objects_exact {os os' : Slice Object} {active : Slice Bool} {selected selected'} {has} (sets : Sets has)
    (run : comdat.select_comdats os active selected = ok (os',selected')) (size : active.val.length = os.val.length) (tidy : ∀ o ∈ os.val, Tidy o) :
    Each (Next active.val) (os.val,has selected) (List.range os.val.length) (os'.val,has selected') := by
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
  refine PartialLoop.returns (inv := fun x => ∃ k, k ≤ os.val.length ∧ x.1 = ⟨⟨os,k⟩,⟨active,k⟩⟩ ∧ ∃ made : List Object, made.length = k ∧
      Each (Next active.val) (os.val,has selected) (List.range k) (made ++ os.val.drop k,has x.2.2) ∧
      ∀ im, im.fst.slice.val.length = os.val.length → (x.2.1 im).fst.slice.val = made ++ im.fst.slice.val.drop k)
    (post := fun r => Each (Next active.val) (os.val,has selected) (List.range os.val.length) (r.2.fst.slice.val,has r.1)) ?_
    ⟨0,Nat.zero_le _,rfl,[],rfl,by simpa using Each.nil,fun im _ => by simp⟩ run_
  rintro ⟨it,back,sel⟩ r ⟨k,le,rfl,made,made_,through,back_⟩ one
  simp only at through back_ one
  unfold comdat.select_comdats_loop.body at one
  obtain ⟨⟨o,it',nb⟩,next,one⟩ := bind_ok.mp one
  rcases next_pair size next with ⟨x,y,hx,hy,rfl,rfl,put⟩ | ⟨full,rfl,rfl,put⟩
  · have lt := (List.getElem?_eq_some_iff.mp hx).1
    -- What one object adds.
    suffices settles : ∃ x' sel', (if y = true then Takes (has sel) x x' (has sel') else x' = x ∧ has sel' = has sel) ∧
        r = ControlFlow.cont (⟨⟨os,k+1⟩,⟨active,k+1⟩⟩,(fun z => back (nb z (some (x',y)))),sel') by
      obtain ⟨x',sel',settles,rfl⟩ := settles
      refine ⟨k+1,lt,rfl,made ++ [x'],by simp [made_],?_,fun im long => ?_⟩
      · rw [List.range_succ]
        refine through.snoc ?_
        unfold Next
        simp only [hy,Option.some.injEq]
        split at settles
        · rename_i on
          rw [ite_eq_left on]
          exact ⟨x,x',by rw [at_made made_,hx],(set_made made_ lt).symm,settles⟩
        · rename_i off
          rw [ite_eq_right off,settles.2,settles.1,← set_made made_ lt]
          have := (at_made (l := os.val) made_).trans hx
          rw [set_there this]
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
      · refine ⟨x,sel,?_,(same one).symm⟩
        rw [ite_eq_left on]
        have none_ := empty_.mp e
        exact ⟨by simp [none_],rfl,by simp [none_],⟨by simp [none_],fun c => absurd none_ c,by simp [none_]⟩,fun _ _ h => h,fun _ _ _ => rfl⟩
      · obtain ⟨⟨s,b2⟩,d,one⟩ := bind_ok.mp one
        have := same d
        simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
        obtain ⟨rfl,rfl⟩ := this
        obtain ⟨⟨b3,s1,sel'⟩,choose,one⟩ := bind_ok.mp one
        obtain ⟨x',mark,one⟩ := bind_ok.mp one
        refine ⟨x',sel',?_,(same one).symm⟩
        rw [ite_eq_left on]
        exact taken sets (tidy x (List.mem_of_getElem? hx)) rfl choose rfl rfl rfl mark
    · exact ⟨x,sel,by rw [ite_eq_right off]; exact ⟨rfl,rfl⟩,(same one).symm⟩
  · cases same one
    simp only [put]
    rw [back_ _ rfl,List.drop_eq_nil_of_le full,List.append_nil]
    have : k = os.val.length := by omega
    subst this
    simpa using through

/-- **An object keeps a COMDAT group exactly if no earlier object in the link has it,** as in the Lean linker (`Link.keeps`), and its members
say so. -/
theorem groups_right {os os' : Slice Object} {active : Slice Bool} {selected selected'} {has} (sets : Sets has)
    (run : comdat.select_comdats os active selected = ok (os',selected')) (size : active.val.length = os.val.length)
    (tidy : ∀ o ∈ os.val, Tidy o) (fresh : ∀ z, ¬has selected z) : Settled active.val os.val os'.val (List.range os.val.length) := by
  obtain ⟨a,_,c⟩ := settled (objects_exact sets run size tidy) List.nodup_range
  exact ⟨a,fun hj on ho => by simpa only [fresh,false_or] using c _ _ _ hj on ho⟩

/-- An object after its groups were decided on: exactly the members of its groups are marked as grouped, if none was before. -/
structure Grouped (o o' : Object) : Prop where
  same_ : Same o o'
  size : o'.comdats.val.length = o.comdats.val.length
  member : ∀ c ∈ o.comdats.val, ∀ p ∈ members o c, p.1 ≠ .Custom ∧ p.1 ≠ .Tag → groupedOf o' p = some true
  alone : Alone o o'
  there : ∀ p : Place, p.1 ≠ .Custom → (lostOf o p).isSome = true → (lostOf o' p).isSome = true

/-- **Whichever groups earlier objects have,** Bald's selection marks the members of all groups of the objects in the link. -/
theorem grouped_right {os os' : Slice Object} {active : Slice Bool} {selected selected'} {has} (sets : Sets has)
    (run : comdat.select_comdats os active selected = ok (os',selected')) (size : active.val.length = os.val.length)
    (tidy : ∀ o ∈ os.val, Tidy o) {i : Nat} {o' : Object} (on : active.val[i]? = some true) (ho : os'.val[i]? = some o') :
    ∃ o, os.val[i]? = some o ∧ Grouped o o' := by
  obtain ⟨a,_,c⟩ := settled (objects_exact sets run size tidy) List.nodup_range
  have lt : i < os.val.length := by rw [← a]; exact (List.getElem?_eq_some_iff.mp ho).1
  obtain ⟨o,h,same_,marked_,there_,alone_,f,f1,_⟩ := c i i o' (List.getElem?_range lt) on ho
  refine ⟨o,h,same_,by rw [f1,List.length_map],fun c m p mp np => ?_,alone_,there_⟩
  refine marked_.grouped {c with discarded := f c.«name»} (by rw [f1]; exact List.mem_map_of_mem m) p ?_ np
  rw [same_.members]; exact mp

theorem again {o o' : Object} {selected selected' b} {has} (sets : Sets has) (tidy : Tidy o) (before : Marked o)
    (run : comdat.reselect o selected = ok (b,o',selected')) : Takes (has selected) o o' (has selected') ∧ (b = false → o' = o) := by
  unfold comdat.reselect at run
  obtain ⟨⟨s,b2⟩,d,run⟩ := bind_ok.mp run
  have := same d
  simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨⟨ch,s1,sel'⟩,choose,run⟩ := bind_ok.mp run
  rcases tested run with ⟨yes,run⟩ | ⟨quiet,run⟩
  · obtain ⟨x',mark,run⟩ := bind_ok.mp run
    have := same run
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl,rfl⟩ := this
    exact ⟨taken sets tidy rfl choose rfl rfl rfl mark,fun no => by rw [no] at yes; cases yes⟩
  · have := same run
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl,rfl⟩ := this
    obtain ⟨through,still⟩ := choose_exact sets tidy.unrejected choose
    cases still (by simpa using quiet)
    obtain ⟨a,d⟩ := chosen through tidy.names
    exact ⟨⟨a,rfl,d,before,fun _ _ h => h,fun _ _ _ => rfl⟩,fun _ => rfl⟩

/-- **The same when Bald selects again** in another order, that in which wasm-ld parses the files. It says whether anything changed. -/
theorem regroups_right {os os' : Slice Object} {active : Slice Bool} {parse : Slice Std.Usize} {selected selected' b} {has} (sets : Sets has)
    (run : comdat.reselect_comdats os active parse selected = ok (b,os',selected')) (tidy : ∀ o ∈ os.val, Tidy o)
    (before : ∀ (i : Nat) o, active.val[i]? = some true → os.val[i]? = some o → Marked o) (once : (parse.val.map (·.val)).Nodup)
    (fresh : ∀ z, ¬has selected z) : Settled active.val os.val os'.val (parse.val.map (·.val)) ∧ (b = false → os' = os) ∧
      ∀ i : Nat, active.val[i]? ≠ some true → os'.val[i]? = os.val[i]? := by
  suffices h : Each (Next active.val) (os.val,has selected) (parse.val.map (·.val)) (os'.val,has selected') ∧ (b = false → os' = os) by
    obtain ⟨h,quiet⟩ := h
    obtain ⟨a,o,c⟩ := settled h once
    exact ⟨⟨a,fun hj on ho => by simpa only [fresh,false_or] using c _ _ _ hj on ho⟩,quiet,fun i off => o i (.inr off)⟩
  unfold comdat.reselect_comdats at run
  obtain ⟨it,into_,run⟩ := bind_ok.mp run
  have : it = ⟨parse,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using into_
  subst this
  unfold comdat.reselect_comdats_loop at run
  refine PartialLoop.returns (inv := fun x => x.1.slice = parse ∧ Each (Next active.val) (os.val,has selected) ((parse.val.take x.1.i).map (·.val))
      (x.2.1.val,has x.2.2.1) ∧ (x.2.2.2 = false → x.2.1 = os)) (post := fun r => Each (Next active.val) (os.val,has selected) (parse.val.map (·.val)) (r.2.1.val,has r.2.2) ∧
      (r.1 = false → r.2.1 = os)) ?_ ⟨rfl,by simpa using Each.nil,fun _ => rfl⟩ run
  rintro ⟨it,ms,sel,ch⟩ r ⟨rfl,sofar,quiet⟩ one
  simp only at sofar quiet one
  unfold comdat.reselect_comdats_loop.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases o with
  | none =>
    cases same one
    rw [List.take_of_length_le (none_ rfl).1] at sofar
    exact ⟨sofar,quiet⟩
  | some i =>
    obtain ⟨at_,step_⟩ := some_ i rfl
    have so : ((it.slice.val.take it'.i).map (·.val)) = (it.slice.val.take it.i).map (·.val) ++ [i.val] := by
      rw [step_,List.take_add_one,at_]; simp
    -- It is not one of those that had their turn.
    have new : i.val ∉ (it.slice.val.take it.i).map (·.val) := by
      have : ((it.slice.val.take (it.i+1)).map (·.val)).Nodup := once.sublist ((List.take_sublist _ _).map _)
      rw [List.take_add_one,at_] at this
      simp only [Option.toList_some,List.map_append,List.map_cons,List.map_nil] at this
      intro m
      exact (List.nodup_append.mp this).2.2 _ m _ (List.mem_singleton_self _) rfl
    have still := (settled sofar (once.sublist ((List.take_sublist _ _).map _))).2.1 i.val (.inl new)
    obtain ⟨b1,on_,one⟩ := bind_ok.mp one
    have on_ := index_slice on_
    rcases tested one with ⟨on,one⟩ | ⟨off,one⟩
    · obtain ⟨⟨o1,back⟩,got,one⟩ := bind_ok.mp one
      obtain ⟨⟨b2,o2,sel'⟩,redo,one⟩ := bind_ok.mp one
      cases same one
      obtain ⟨here,put⟩ := index_mut_slice got
      rw [on] at on_
      have here' := still.symm.trans here
      obtain ⟨takes,silent⟩ := again sets (tidy o1 (List.mem_of_getElem? here')) (before _ _ on_ here') redo
      refine ⟨slice_,?_,fun none_ => ?_⟩
      · simp only [so]
        refine sofar.snoc ?_
        unfold Next
        rw [ite_eq_left on_]
        exact ⟨o1,o2,here,put o2,takes⟩
      · simp only [Bool.or_eq_false_iff] at none_
        have e := silent none_.2
        subst e
        have : back o2 = ms := by
          refine Slice.eq_iff _ _ |>.mpr ?_
          rw [put,set_there here]
        simp only [this]
        exact quiet none_.1
    · cases same one
      refine ⟨slice_,?_,quiet⟩
      simp only [so]
      refine sofar.snoc ?_
      unfold Next
      rw [ite_eq_right (by rw [on_]; simpa using off)]

#print axioms groups_right
#print axioms grouped_right
#print axioms regroups_right
end WasmGroups
