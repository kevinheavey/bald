import GrownWalk

/-! The names whose storage a weak definition interrupted: their events are the libraries that have them and the symbols of the objects, in the order of the command. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_resolve_dso_commons
open bald_resolve_types (Global Definition)
open bald_input_types (GlobalId ObjectFile)
open bald_elf_abi (Sym)
open GrownEvents
open ForLoops (over left numbered Reads reads reads_numbered reads_vec)
variable {σ : Type} [Foreign σ]

/-- What a symbol of an object adds to the events of its name. -/
def symbolEvent (s : Sym) : Option lld.Event :=
  if s.st_shndx.val = 0xfff2 then some (.Common s.st_size) else if s.st_shndx.val ≠ 0 ∧ s.st_info.val / 16 = 2 then some .Weak else none

/-- The events of the name `k` in one object, which is at the place `at_` of the command. -/
def objectEvents (at_ : Nat) (k : GlobalId) (xs : List (Sym × GlobalId)) : List (Nat × Nat × lld.Event) :=
  xs.filterMap fun x => if x.2 = k then (symbolEvent x.1).map (at_,1,·) else none

/-- Each name keeps its events and gets more, and no name comes or goes. -/
def Grew (m m' : Events) (more : GlobalId → List (Nat × Nat × lld.Event)) : Prop :=
  Once m' ∧ ∀ k, (heard m k = none → heard m' k = none) ∧ ∀ l, heard m k = some l → ∃ l', heard m' k = some (l++l') ∧ l'.map view = more k

theorem Grew.refl {m : Events} (once : Once m) : Grew m m fun _ => [] := ⟨once,fun k => ⟨id,fun l h => ⟨[],by simpa using h,rfl⟩⟩⟩

theorem Grew.trans {m m' m'' : Events} {f g} (a : Grew m m' f) (b : Grew m' m'' g) : Grew m m'' fun k => f k ++ g k := by
  refine ⟨b.1,fun k => ⟨fun h => (b.2 k).1 ((a.2 k).1 h),fun l h => ?_⟩⟩
  obtain ⟨l1,h1,e1⟩ := (a.2 k).2 l h
  obtain ⟨l2,h2,e2⟩ := (b.2 k).2 _ h1
  exact ⟨l1++l2,by rw [h2,List.append_assoc],by rw [List.map_append,e1,e2]⟩

/-- What two slice iterators still give together. -/
def pairs {A B : Type} (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter A) (core.slice.iter.Iter B)) : List (A × B) := (left it.fst).zip (left it.snd)

theorem reads_pairs {A B : Type} : Reads (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next (core.iter.traits.iterator.IteratorSliceIter A)
    (core.iter.traits.iterator.IteratorSliceIter B)) pairs fun _ x => x := by
  intro it o it' h
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at h
  obtain ⟨⟨a,ia⟩,one,h⟩ := bound h
  have one := reads _ _ _ one
  cases a with
  | none => cases same h; simp only at one; simp [pairs,one]
  | some a =>
    obtain ⟨⟨b,ib⟩,two,h⟩ := bound h
    have two := reads _ _ _ two
    cases b with
    | none => cases same h; simp only at one two; simp [pairs,two]
    | some b => cases same h; simp only at one two; simp [pairs,one,two]

theorem symbols_exact {at_ : Std.Usize} {it : core.iter.adapters.zip.Zip (core.slice.iter.Iter Sym) (core.slice.iter.Iter GlobalId)} {m m' : Events} (once : Once m)
    (ran : lld.grow_loop3_loop0 it m at_ = ok m') : Grew m m' fun k => objectEvents at_.val k (pairs it) := by
  unfold lld.grow_loop3_loop0 at ran
  refine over (rem := pairs) (inv := fun seen m1 => Grew m m1 fun k => objectEvents at_.val k seen) (post := fun m1 => Grew m m1 fun k => objectEvents at_.val k (pairs it)) ran
    (Grew.refl once) ?_
  intro seen jt m1 r cut here run
  unfold lld.grow_loop3_loop0.body at run
  obtain ⟨⟨o,jt'⟩,took,run⟩ := bound run
  have step := reads_pairs _ _ _ took
  cases o with
  | none => cases same run; exact ⟨step,id⟩
  | some p =>
    obtain ⟨s,id_⟩ := p
    dsimp only at run
    obtain ⟨⟨o1,back⟩,get,run⟩ := bound run
    obtain ⟨one,two,three,four,five⟩ := found get here.1
    -- One more symbol, with this event for its name.
    have quiet (h : heard m1 id_ = none ∨ symbolEvent s = none) : Grew m m1 fun k => objectEvents at_.val k (seen ++ [(s,id_)]) := by
      have := here.trans (Grew.refl here.1)
      refine ⟨here.1,fun k => ⟨(here.2 k).1,fun l hl => ?_⟩⟩
      obtain ⟨l',a,b⟩ := (here.2 k).2 l hl
      refine ⟨l',a,b.trans ?_⟩
      simp only [objectEvents,List.filterMap_append]
      by_cases is : id_ = k
      · subst is
        rcases h with h | h
        · rw [h] at a; cases a
        · simp [h]
      · simp [is]
    have loud {e : lld.Event} (h : symbolEvent s = some e) {l0 : alloc.vec.Vec Ev} (is : o1 = some l0) {l1 : alloc.vec.Vec Ev} (push : l0.push (at_,1#usize,e) = ok l1) :
        Grew m (back (some l1)) fun k => objectEvents at_.val k (seen ++ [(s,id_)]) := by
      have now := five l1 (by rw [is]; simp)
      have old : heard m1 id_ = some l0.val := by rw [← one,is]; rfl
      refine ⟨two _,fun k => ⟨fun no => ?_,fun l hl => ?_⟩⟩
      · have := (here.2 k).1 no
        rw [now,ite_eq_right fun x => by rw [x,old] at this; cases this]; exact this
      · obtain ⟨l',a,b⟩ := (here.2 k).2 l hl
        rw [now]
        simp only [objectEvents,List.filterMap_append]
        by_cases is : k = id_
        · subst is
          have eq := Option.some.inj (old.symm.trans a)
          exact ⟨l' ++ [(at_,1#usize,e)],by rw [ite_eq_left rfl,pushed _ push,eq,List.append_assoc],by rw [List.map_append,b]; simp [h,view,objectEvents]⟩
        · exact ⟨l',by rw [ite_eq_right is]; exact a,by rw [b]; simp [Ne.symm is,objectEvents]⟩
    cases o1 with
    | none =>
      cases same run
      rw [four rfl]
      exact ⟨_,step,quiet (.inl one.symm)⟩
    | some l0 =>
      have com : s.is_common = ok (decide (s.st_shndx.val = 0xfff2)) := by
        simp only [Sym.is_common,bald_elf_abi.SHN_COMMON]; congr 1; exact Bool.eq_iff_iff.mpr (by simp; scalar_tac)
      have und : s.is_undef = ok (decide (s.st_shndx.val = 0)) := by
        simp only [Sym.is_undef,bald_elf_abi.SHN_UNDEF]; congr 1; exact Bool.eq_iff_iff.mpr (by simp; scalar_tac)
      have bin : s.binding = ok (Std.U8.wrapping_shr s.st_info (IScalar.hcast .U32 4#i32)) := rfl
      have top : (Std.U8.wrapping_shr s.st_info (IScalar.hcast .U32 4#i32) = bald_elf_types.STB_WEAK) ↔ s.st_info.val/16 = 2 := by
        rw [bald_elf_types.STB_WEAK]
        have : (Std.U8.wrapping_shr s.st_info (IScalar.hcast .U32 4#i32)).val = s.st_info.val/16 := by
          change (s.st_info.bv >>> 4).toNat = _
          rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
        constructor
        · intro h; rw [← this,h]; rfl
        · intro h; exact UScalar.eq_of_val_eq (this.trans h)
      have back_ : back (some l0) = m1 := three
      rw [com,und,bin] at run
      simp only [bind_ok] at run
      by_cases c : s.st_shndx.val = 0xfff2
      · simp only [c,decide_true,ite_true] at run
        obtain ⟨l1,push,run⟩ := bound run
        cases same run
        exact ⟨_,step,loud (e := .Common s.st_size) (by simp [symbolEvent,c]) rfl push⟩
      simp only [c,decide_false,Bool.false_eq_true,ite_false] at run
      by_cases u : s.st_shndx.val = 0
      · simp only [u,decide_true,ite_true] at run
        cases same run
        rw [back_]
        exact ⟨_,step,quiet (.inr (by simp [symbolEvent,u]))⟩
      simp only [u,decide_false,Bool.false_eq_true,ite_false,top] at run
      by_cases w : s.st_info.val/16 = 2
      · simp only [w,ite_true] at run
        obtain ⟨l1,push,run⟩ := bound run
        cases same run
        exact ⟨_,step,loud (e := .Weak) (by simp [symbolEvent,c,u,w]) rfl push⟩
      · simp only [w,ite_false] at run
        cases same run
        rw [back_]
        exact ⟨_,step,quiet (.inr (by simp [symbolEvent,c,w]))⟩

/-- The events of the name `k` in the object with the number `x.2`. -/
def fileEvents (numbers : List (Slice GlobalId)) (ranks : Slice Std.Usize) (k : GlobalId) (x : ObjectFile (σ := σ) × Nat) : List (Nat × Nat × lld.Event) :=
  objectEvents (rank ranks x.2) k ((x.1.symbols.val.drop x.1.first_global.val).zip ((numbers[x.2]?.map (·.val)).getD []))

theorem files_exact {files : Slice (ObjectFile (σ := σ))} {numbers : alloc.vec.Vec (Slice GlobalId)} {ranks : Slice Std.Usize} {m m' : Events} (once : Once m)
    (ran : lld.grow_loop3 ⟨⟨files,0⟩,0#usize⟩ numbers ranks m = ok m') : Grew m m' fun k => files.val.zipIdx.flatMap (fileEvents numbers.val ranks k) := by
  unfold lld.grow_loop3 at ran
  refine over (rem := numbered) (inv := fun seen m1 => Grew m m1 fun k => seen.flatMap (fileEvents numbers.val ranks k))
    (post := fun m1 => Grew m m1 fun k => files.val.zipIdx.flatMap (fileEvents numbers.val ranks k)) ran (Grew.refl once) ?_
  intro seen jt m1 r cut here run
  unfold lld.grow_loop3.body at run
  obtain ⟨⟨o,jt'⟩,took,run⟩ := bound run
  have step := reads_numbered _ _ _ took
  cases o with
  | none => cases same run; exact ⟨step,id⟩
  | some p =>
    obtain ⟨n,f⟩ := p
    obtain ⟨o1,get_,run⟩ := bound run
    obtain ⟨o2,copied,run⟩ := bound run
    obtain ⟨at_,is,run⟩ := bound run
    have place := ranked get_ copied is
    obtain ⟨s1,cut1,run⟩ := bound run
    have part : s1.val = f.symbols.val.drop f.first_global.val := by
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at cut1
      split at cut1
      · cases same cut1; simp
      · simp at cut1
    obtain ⟨i1,iter1,run⟩ := bound run
    cases same iter1
    obtain ⟨s2,at2,run⟩ := bound run
    have at2 := got _ at2
    obtain ⟨i2,iter2,run⟩ := bound run
    cases same iter2
    obtain ⟨z,zipped,run⟩ := bound run
    unfold core.iter.traits.iterator.Iterator.zip.trait_default core.iter.traits.iterator.Iterator.zip.default at zipped
    obtain ⟨b,blanket,zipped⟩ := bound zipped
    cases same blanket
    cases same zipped
    obtain ⟨m2,more,run⟩ := bound run
    cases same run
    refine ⟨_,step,?_⟩
    have := here.trans (symbols_exact here.1 more)
    simpa [fileEvents,pairs,left,part,place,at2] using this

/-- What the name is after one more event. -/
def react : lld.State → lld.Event → lld.State
  | .Empty, .Common n => .Common n
  | .Empty, .Weak => .Weak
  | .Empty, .Shared n => .Shared n
  | .Shared old, .Common n => .Common (core.cmp.impls.OrdU64.max old n)
  | .Shared _, .Weak => .Weak
  | .Shared old, .Shared _ => .Shared old
  | .Weak, .Common n => .Common n
  | .Weak, .Weak => .Weak
  | .Weak, .Shared _ => .Weak
  | .Common old, .Common n => .Common (core.cmp.impls.OrdU64.max old n)
  | .Common old, .Weak => .Common old
  | .Common old, .Shared n => .Common (core.cmp.impls.OrdU64.max old n)

theorem reacts_exact {l : alloc.vec.Vec Ev} {s : lld.State} (ran : lld.grow_loop4_loop0 l .Empty = ok s) : s = (l.val.map (·.2.2)).foldl react .Empty := by
  unfold lld.grow_loop4_loop0 at ran
  refine over (rem := fun v => alloc.vec.Vec.val v) (inv := fun (seen : List Ev) s => s = (seen.map (·.2.2)).foldl react .Empty)
    (post := fun s => s = (l.val.map (·.2.2)).foldl react .Empty) ran rfl ?_
  intro seen it s r cut here run
  unfold lld.grow_loop4_loop0.body at run
  obtain ⟨⟨o,it'⟩,took,run⟩ := bound run
  have step := reads_vec _ _ _ took
  cases o with
  | none => cases same run; exact ⟨step,id⟩
  | some e =>
    obtain ⟨a,b,e⟩ := e
    have go : r = cont (it',react s e) := by
      cases s <;> cases e <;> first | exact (same run).symm | (obtain ⟨_,lifted,run⟩ := bound run; cases same lifted; exact (same run).symm)
    subst go
    exact ⟨_,step,by rw [List.map_append,List.foldl_append,← here]; rfl⟩

/-- The order of the command, in which a library comes before the symbols of an object at the same place. -/
def before (a b : Nat × Nat × lld.Event) : Bool := decide (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.1 ≤ b.2.1)

/-- What the name is after all events. -/
def replay (es : List (Nat × Nat × lld.Event)) : lld.State := ((es.mergeSort before).map (·.2.2)).foldl react .Empty

/-- The sort by the first two numbers of an event, which leaves equal ones in their order. -/
theorem sort_ok (s : Slice Ev) : ∃ out : Slice Ev, alloc.slice.Slice.sort_by_key lld.grow.closure_6.Insts.CoreOpsFunctionFnMutTupleShared9TupleUsizeUsizeEventPairUsizeUsize
    (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) s () = ok out ∧ out.val.map view = (s.val.map view).mergeSort before := by
  unfold alloc.slice.Slice.sort_by_key
  let below (a b : Ev) : Bool := decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.1.val < b.2.1.val)
  have order : bald_par.sort.Order (fun a b : Ev => do
      let (x,_) ← lld.grow.closure_6.Insts.CoreOpsFunctionFnMutTupleShared9TupleUsizeUsizeEventPairUsizeUsize.call_mut () a
      let (y,_) ← lld.grow.closure_6.Insts.CoreOpsFunctionFnMutTupleShared9TupleUsizeUsizeEventPairUsizeUsize.call_mut () b
      (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp x y) s.val below := by
    refine ⟨fun a _ b _ => ⟨(compare a.1.val b.1.val).then (compare a.2.1.val b.2.1.val),?_,?_⟩,fun a _ b _ h => ?_,fun a _ b _ c _ h h' => ?_⟩
    · obtain ⟨a1,a2,a3⟩ := a
      obtain ⟨b1,b2,b3⟩ := b
      simp only [lld.grow.closure_6.Insts.CoreOpsFunctionFnMutTupleShared9TupleUsizeUsizeEventPairUsizeUsize.call_mut,bind_tc_ok,core.tuple.OrdPair.cmp,
        core.cmp.impls.OrdUsize.cmp]
      cases h : compare a1.val b1.val <;> simp [h,Ordering.then]
    · cases h : compare a.1.val b.1.val with
      | lt => simp [below,Ordering.then,Nat.compare_eq_lt.mp h]
      | eq => have := Nat.compare_eq_eq.mp h; simp [below,Ordering.then,this,Nat.compare_eq_lt]
      | gt => have := Nat.compare_eq_gt.mp h; simp [below,Ordering.then]; omega
    · simp only [below,decide_eq_true_eq,decide_eq_false_iff_not] at h ⊢; omega
    · simp only [below,decide_eq_false_iff_not] at h h' ⊢; omega
  obtain ⟨out,run,is⟩ := ParLaws.stable_ok order
  refine ⟨out,run,?_⟩
  rw [is]
  refine List.map_mergeSort fun a _ b _ => ?_
  simp only [below,before,view]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true',decide_eq_false_iff_not]
  exact ⟨fun h => decide_eq_true (by omega),fun h => by have := of_decide_eq_true h; omega⟩

theorem sorted_exact {s out : Slice Ev} (ran : alloc.slice.Slice.sort_by_key lld.grow.closure_6.Insts.CoreOpsFunctionFnMutTupleShared9TupleUsizeUsizeEventPairUsizeUsize
    (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) s () = ok out) : out.val.map view = (s.val.map view).mergeSort before := by
  obtain ⟨out',run,is⟩ := sort_ok s
  cases same (run.symm.trans ran)
  exact is

/-- Storage gets the size that its events give. -/
def resized (s : lld.State) (g : Global (σ := σ)) : Global (σ := σ) :=
  match s, g.def with
  | .Common n, .Common _ a => {g with «def» := .Common n a}
  | _, _ => g

theorem replayed_exact {m : Events} (once : Once m) {l : List (GlobalId × alloc.vec.Vec Ev)} (all : l.Perm m.entries) {v v' : alloc.vec.Vec (Global (σ := σ))}
    (ran : lld.grow_loop4 l v = ok v') : v'.val.length = v.val.length ∧ (∀ k es, heard m k = some es → v'.val[k.val]? = (v.val[k.val]?).map (resized (replay (es.map view)))) ∧
      ∀ i, (∀ k : GlobalId, k.val = i → heard m k = none) → v'.val[i]? = v.val[i]? := by
  have keys : (l.map (·.1)).Nodup := (all.map _).nodup_iff.mpr once
  unfold lld.grow_loop4 at ran
  have walked := over (rem := fun (l : List (GlobalId × alloc.vec.Vec Ev)) => l) (inv := fun seen (v1 : alloc.vec.Vec (Global (σ := σ))) => v1.val.length = v.val.length ∧
      (∀ e ∈ seen, v1.val[e.1.val]? = (v.val[e.1.val]?).map (resized (replay (e.2.val.map view)))) ∧ ∀ i, (∀ e ∈ seen, e.1.val ≠ i) → v1.val[i]? = v.val[i]?)
    (post := fun v1 => v1.val.length = v.val.length ∧ (∀ e ∈ l, v1.val[e.1.val]? = (v.val[e.1.val]?).map (resized (replay (e.2.val.map view)))) ∧
      ∀ i, (∀ e ∈ l, e.1.val ≠ i) → v1.val[i]? = v.val[i]?) ran ⟨rfl,by simp,fun _ _ => rfl⟩ ?_
  · obtain ⟨long,yes,no⟩ := walked
    refine ⟨long,fun k es h => ?_,fun i h => no i fun e mem is => ?_⟩
    · obtain ⟨w,mem,rfl⟩ := (heard_some once).mp h
      exact yes (k,w) (all.mem_iff.mpr mem)
    · have := h e.1 is
      rw [heard_none] at this
      exact this (List.mem_map_of_mem (all.mem_iff.mp mem))
  intro seen l1 v1 r cut here run
  unfold lld.grow_loop4.body at run
  obtain ⟨⟨o,l2⟩,took,run⟩ := bound run
  have took : (l1.head?,l1.tail) = (o,l2) := same took
  cases l1 with
  | nil => cases took; cases same run; exact ⟨rfl,id⟩
  | cons e l1 =>
    cases took
    obtain ⟨k,es⟩ := e
    obtain ⟨⟨s,back⟩,view_,run⟩ := bound run
    cases same view_
    obtain ⟨s1,sort,run⟩ := bound run
    have sort : s1.val.map view = (es.val.map view).mergeSort before := sorted_exact sort
    obtain ⟨es1,iter1,run⟩ := bound run
    cases same iter1
    obtain ⟨st,acts,run⟩ := bound run
    have acts := reacts_exact acts
    have st_ : st = replay (es.val.map view) := by
      rw [acts,replay,← sort,List.map_map]; rfl
    -- The name comes once.
    have fresh : ∀ e ∈ seen, e.1.val ≠ k.val := by
      rw [cut,List.map_append] at keys
      intro e mem is
      exact (List.nodup_append.mp keys).2.2 _ (List.mem_map_of_mem (f := (·.1)) mem) k (by simp) (UScalar.eq_of_val_eq is)
    obtain ⟨long,yes,no⟩ := here
    have old := no k.val fresh
    have close {v2 : alloc.vec.Vec (Global (σ := σ))} (len : v2.val.length = v1.val.length) (at_ : v2.val[k.val]? = (v1.val[k.val]?).map (resized st))
        (rest_ : ∀ i, i ≠ k.val → v2.val[i]? = v1.val[i]?) : v2.val.length = v.val.length ∧
          (∀ e ∈ seen ++ [(k,es)], v2.val[e.1.val]? = (v.val[e.1.val]?).map (resized (replay (e.2.val.map view)))) ∧
          ∀ i, (∀ e ∈ seen ++ [(k,es)], e.1.val ≠ i) → v2.val[i]? = v.val[i]? := by
      refine ⟨len.trans long,fun e mem => ?_,fun i h => ?_⟩
      · rcases List.mem_append.mp mem with mem | mem
        · rw [rest_ _ (fresh e mem)]; exact yes e mem
        · cases List.mem_singleton.mp mem; rw [at_,old,st_]
      · rw [rest_ i fun is => h (k,es) (by simp) is.symm]
        exact no i fun e mem => h e (List.mem_append_left _ mem)
    have idle (h : ∀ g, resized (σ := σ) st g = g) := close (v2 := v1) rfl (by cases v1.val[k.val]? <;> simp [h]) fun _ _ => rfl
    cases st with
    | Empty | Shared | Weak => cases same run; exact ⟨(k,es),rfl,idle fun _ => rfl⟩
    | Common n =>
      obtain ⟨i,idx,run⟩ := bound run
      cases same idx
      obtain ⟨⟨g,back2⟩,at_,run⟩ := bound run
      obtain ⟨here2,put⟩ := got_mut _ at_
      have num : (UScalar.cast .Usize k).val = k.val := by simp
      rw [num] at here2 put
      dsimp only at here2 put run
      have lt := (List.getElem?_eq_some_iff.mp here2).1
      have done_ : r = cont (l1,back2 (resized (.Common n) g)) := by
        obtain ⟨_,_,d,_,_,_,_,_,_,_,_⟩ := g
        cases d <;> exact (same run).symm
      subst done_
      exact ⟨(k,es),rfl,close (by rw [put,List.length_set]) (by rw [put,List.getElem?_set_self lt,here2]; rfl) fun i ne => by rw [put,List.getElem?_set_ne ne.symm]⟩

#print axioms symbols_exact
#print axioms files_exact
#print axioms reacts_exact
#print axioms sorted_exact
#print axioms replayed_exact
end bald_resolve_dso_commons
