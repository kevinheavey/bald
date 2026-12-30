import LayoutTypes
import PartialLoop
import ParseRun
import LoopRounds

/-! `GlobalSet` in `bald-layout-types`, which many parts of an ELF link ask whether a name is in a list: the names that the loader binds, those with a canonical PLT entry, the exported ones.
For short lists it is a hash set, and for long ones a table with one byte for each name of the link. Either way, it has exactly the names of the list. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_types
open bald_layout_types.bald_input_types (GlobalId)
open PartialLoop (Gives bound returns)
open ParseRun (same)
namespace GlobalSets
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- One step of a run whose result is known. -/
theorem then_ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : Result β} (h : x = ok a) (g : f a = y) : (do let z ← x; f z) = y := by rw [h,bind_ok]; exact g

theorem index_ok {g : GlobalId} {i : Std.Usize} (run : GlobalId.index g = ok i) : i.val = g.val := by
  unfold GlobalId.index at run
  have := same run
  rw [← this]
  simp

/-- The names whose byte is set are those of the list, of the `n` names that the table is for. -/
def Marks (table : List Std.U8) (n : Nat) (names : List GlobalId) : Prop :=
  table.length = n ∧ ∀ (g : GlobalId) b, table[g.val]? = some b → (b ≠ 0#u8 ↔ g ∈ names)

theorem Marks.next {table table' : Slice Std.U8} {n : Nat} {names : List GlobalId} {g : GlobalId} {i : Std.Usize} (h : Marks table.val n names) (at_ : GlobalId.index g = ok i)
    (set : Slice.update table i 1#u8 = ok table') : Marks table'.val n (names ++ [g]) := by
  have at_ := index_ok at_
  unfold Slice.update at set
  split at set
  · simp at set
  rename_i old here
  cases same set
  have lt : i.val < table.val.length := by
    simpa using (List.getElem?_eq_some_iff.mp here).1
  refine ⟨by simpa using h.1,fun k b is => ?_⟩
  replace is : (table.val.set i.val 1#u8)[k.val]? = some b := by simpa using is
  rw [List.getElem?_set] at is
  rw [List.mem_append,List.mem_singleton]
  split at is
  · rename_i eq
    have : g = k := UScalar.eq_of_val_eq (by omega)
    subst this
    try rw [ite_eq_left lt] at is
    cases is
    simp
  · rename_i ne
    have : k ≠ g := by rintro rfl; omega
    simpa [this] using h.2 k b is

/-- One name after another. -/
theorem singles {names before : List GlobalId} {table after : Slice Std.U8} {l : Slice GlobalId} {n : Nat} (h : Marks table.val n before) (is : names = before ++ l.val)
    (run : GlobalSet.dense_from_slice_loop1 ⟨l,0⟩ table = ok after) : Marks after.val n names := by
  unfold GlobalSet.dense_from_slice_loop1 at run
  refine returns (inv := fun x : core.slice.iter.Iter GlobalId × Slice Std.U8 => x.1.slice = l ∧ Marks x.2.val n (before ++ l.val.take x.1.i)) (post := fun x => Marks x.val n names) ?_
    ⟨rfl,by simpa using h⟩ run
  rintro ⟨it,table⟩ r ⟨rfl,h⟩ body
  unfold GlobalSet.dense_from_slice_loop1.body at body
  dsimp only at body h
  obtain ⟨⟨o,it'⟩,took,body⟩ := bound body
  obtain ⟨kept,ended,found⟩ := PartialLoop.next_element _ took
  dsimp only at kept ended found body
  cases o with
  | none =>
    cases same body
    rw [List.take_of_length_le (ended rfl).1] at h
    exact is ▸ h
  | some g =>
    obtain ⟨i,at_,body⟩ := bound body
    obtain ⟨s,set,body⟩ := bound body
    cases same body
    obtain ⟨here,next⟩ := found g rfl
    refine ⟨kept,?_⟩
    have := h.next at_ set
    rwa [next,List.take_add_one,here,Option.toList_some,← List.append_assoc]

theorem array_at {T : Type} {a : Array T 8#usize} {i : Std.Usize} {x} (run : Array.index_usize a i = ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at run
  split at run
  · simp at run
  · rename_i y here
    cases same run
    simpa using here

/-- The names of a group. -/
theorem eight_of {T : Type} {a : Array T 8#usize} {a0 a1 a2 a3 a4 a5 a6 a7 : T} (h0 : Array.index_usize a 0#usize = ok a0) (h1 : Array.index_usize a 1#usize = ok a1)
    (h2 : Array.index_usize a 2#usize = ok a2) (h3 : Array.index_usize a 3#usize = ok a3) (h4 : Array.index_usize a 4#usize = ok a4) (h5 : Array.index_usize a 5#usize = ok a5)
    (h6 : Array.index_usize a 6#usize = ok a6) (h7 : Array.index_usize a 7#usize = ok a7) : a.val = [a0,a1,a2,a3,a4,a5,a6,a7] := by
  have size : a.val.length = 8 := a.property
  have h0 := array_at h0; have h1 := array_at h1; have h2 := array_at h2; have h3 := array_at h3
  have h4 := array_at h4; have h5 := array_at h5; have h6 := array_at h6; have h7 := array_at h7
  apply List.ext_getElem?
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · rw [List.getElem?_eq_none (by omega)]; rfl

/-- Eight names at a time. -/
theorem eights {before : List GlobalId} {table after : Slice Std.U8} {l : Slice (Array GlobalId 8#usize)} {n : Nat} (h : Marks table.val n before)
    (run : GlobalSet.dense_from_slice_loop0 ⟨l,0⟩ table = ok after) : Marks after.val n (before ++ l.val.flatMap (·.val)) := by
  unfold GlobalSet.dense_from_slice_loop0 at run
  refine returns (inv := fun x : core.slice.iter.Iter (Array GlobalId 8#usize) × Slice Std.U8 => x.1.slice = l ∧ Marks x.2.val n (before ++ (l.val.take x.1.i).flatMap (·.val)))
    (post := fun x => Marks x.val n (before ++ l.val.flatMap (·.val))) ?_ ⟨rfl,by simpa using h⟩ run
  rintro ⟨it,table⟩ r ⟨rfl,h⟩ body
  unfold GlobalSet.dense_from_slice_loop0.body at body
  dsimp only at body h
  obtain ⟨⟨o,it'⟩,took,body⟩ := bound body
  obtain ⟨kept,ended,found⟩ := PartialLoop.next_element _ took
  dsimp only at kept ended found body
  cases o with
  | none =>
    cases same body
    rwa [List.take_of_length_le (ended rfl).1] at h
  | some a =>
    obtain ⟨here,next⟩ := found a rfl
    obtain ⟨a0,e0,body⟩ := bound body
    obtain ⟨a1,e1,body⟩ := bound body
    obtain ⟨a2,e2,body⟩ := bound body
    obtain ⟨a3,e3,body⟩ := bound body
    obtain ⟨a4,e4,body⟩ := bound body
    obtain ⟨a5,e5,body⟩ := bound body
    obtain ⟨a6,e6,body⟩ := bound body
    obtain ⟨a7,e7,body⟩ := bound body
    obtain ⟨_,i0,body⟩ := bound body
    obtain ⟨_,s0,body⟩ := bound body
    obtain ⟨_,i1,body⟩ := bound body
    obtain ⟨_,s1,body⟩ := bound body
    obtain ⟨_,i2,body⟩ := bound body
    obtain ⟨_,s2,body⟩ := bound body
    obtain ⟨_,i3,body⟩ := bound body
    obtain ⟨_,s3,body⟩ := bound body
    obtain ⟨_,i4,body⟩ := bound body
    obtain ⟨_,s4,body⟩ := bound body
    obtain ⟨_,i5,body⟩ := bound body
    obtain ⟨_,s5,body⟩ := bound body
    obtain ⟨_,i6,body⟩ := bound body
    obtain ⟨_,s6,body⟩ := bound body
    obtain ⟨_,i7,body⟩ := bound body
    obtain ⟨_,s7,body⟩ := bound body
    cases same body
    refine ⟨kept,?_⟩
    have all := (((((((h.next i0 s0).next i1 s1).next i2 s2).next i3 s3).next i4 s4).next i5 s5).next i6 s6).next i7 s7
    rw [next,List.take_add_one,here,Option.toList_some,List.flatMap_append,← List.append_assoc]
    simpa [eight_of e0 e1 e2 e3 e4 e5 e6 e7] using all

/-- The table that a long list starts with. -/
theorem zeros {n : Std.Usize} {v : alloc.rcs.arc.Arc (Slice Std.U8)}
    (run : core.iter.traits.iterator.Iterator.collect.default (core.iter.sources.repeat_n.RepeatN.Insts.CoreIterTraitsIteratorIterator core.clone.CloneU8)
      (alloc.rcs.arc.ArcSlice.Insts.CoreIterTraitsCollectFromIterator Std.U8) (0#u8,n) = ok v) : Slice.val v = List.replicate n.val 0#u8 := by
  unfold core.iter.traits.iterator.Iterator.collect.default alloc.rcs.arc.ArcSlice.Insts.CoreIterTraitsCollectFromIterator
    alloc.rcs.arc.ArcSlice.Insts.CoreIterTraitsCollectFromIterator.from_iter at run
  obtain ⟨i,into,run⟩ := bound run
  cases same into
  obtain ⟨w,looped,run⟩ := bound run
  cases same run
  suffices w.val = List.replicate n.val 0#u8 by
    show (alloc.vec.Vec.deref w).val = _
    rw [← this]; simp [alloc.vec.Vec.deref]
  refine returns (inv := fun x : (Std.U8 × Std.Usize) × alloc.vec.Vec Std.U8 => x.1.1 = 0#u8 ∧ x.1.2.val ≤ n.val ∧ x.2.val = List.replicate (n.val-x.1.2.val) 0#u8)
    (post := fun x => x.val = List.replicate n.val 0#u8) ?_ ⟨rfl,Nat.le_refl _,by simp⟩ looped
  rintro ⟨⟨x,k⟩,w⟩ r ⟨rfl,le,is⟩ body
  dsimp only at body le is
  obtain ⟨⟨o,rn⟩,took,body⟩ := bound body
  change core.iter.sources.repeat_n.RepeatN.Insts.CoreIterTraitsIteratorIterator.next _ _ = _ at took
  unfold core.iter.sources.repeat_n.RepeatN.Insts.CoreIterTraitsIteratorIterator.next at took
  dsimp only at took
  split at took
  · rename_i none_
    cases same took
    cases same body
    show w.val = _
    rw [is,none_]; rfl
  · rename_i some_
    obtain ⟨m,less,took⟩ := bound took
    cases same took
    obtain ⟨w',push,body⟩ := bound body
    cases same body
    have pushed := PartialLoop.pushed _ push
    obtain ⟨m',less',_,value⟩ := Straight.minusSize k 1#usize (by scalar_tac)
    cases same (less.symm.trans less')
    have value : m.val = k.val-1 := value
    refine ⟨rfl,by dsimp only; omega,?_⟩
    dsimp only
    rw [pushed,is,show n.val-m.val = n.val-k.val+1 by omega,List.replicate_succ']

theorem long_has {l : Slice GlobalId} {n : Std.Usize} {s : GlobalSet} (run : GlobalSet.dense_from_slice l n = ok s) : ∃ table : Slice Std.U8, s = .Dense table ∧ Marks table.val n.val l.val := by
  unfold GlobalSet.dense_from_slice at run
  obtain ⟨rn,start,run⟩ := bound run
  cases same start
  obtain ⟨flags,made,run⟩ := bound run
  obtain ⟨⟨o,back⟩,one,run⟩ := bound run
  cases same one
  obtain ⟨⟨table,back⟩,two,run⟩ := bound run
  cases same two
  obtain ⟨⟨groups,tail⟩,cut,run⟩ := bound run
  obtain ⟨it,three,run⟩ := bound run
  cases same three
  obtain ⟨first,many,run⟩ := bound run
  obtain ⟨it,four,run⟩ := bound run
  cases same four
  obtain ⟨last,few,run⟩ := bound run
  cases same run
  refine ⟨last,rfl,?_⟩
  obtain ⟨⟨p,b⟩,cut',_,_,_,_,whole,_⟩ := Straight.result (core.slice.Slice.as_chunks_mut.spec 8#usize l (by decide))
  unfold core.slice.Slice.as_chunks_mut at cut'
  obtain ⟨parts,again,cut'⟩ := bound cut'
  cases same (cut.symm.trans again)
  cases (Prod.mk.inj (same cut')).1
  have empty : Marks (Slice.val flags) n.val [] := by
    rw [zeros made]
    refine ⟨by simp,fun g b is => ?_⟩
    have := List.eq_of_mem_replicate (List.mem_of_getElem? is)
    simp [this]
  exact singles (eights empty many) whole.symm few

/-- What `contains` finds in a table. -/
theorem table_has {l : Slice GlobalId} {n : Std.Usize} {s : GlobalSet} (h : ∃ table : Slice Std.U8, s = .Dense table ∧ Marks table.val n.val l.val) :
    ∀ g : GlobalId, g.val < n.val → s.contains g = ok (decide (g ∈ l.val)) := by
  obtain ⟨table,rfl,size,marks⟩ := h
  intro g lt
  obtain ⟨b,is⟩ : ∃ b, table.val[g.val]? = some b := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  have at_ : (UScalar.cast .Usize g : Std.Usize).val = g.val := by simp
  have read : Slice.index_usize table (UScalar.cast .Usize g) = ok b := by
    unfold Slice.index_usize
    rw [show table[(UScalar.cast .Usize g : Std.Usize)]? = some b by simpa using is]
  have run : GlobalSet.contains (.Dense table) g = (do let i1 ← Slice.index_usize table (UScalar.cast .Usize g); ok (i1 != 0#u8)) := by
    unfold GlobalSet.contains
    simp only [alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref,GlobalId.index,bind_ok]
  rw [run,read,bind_ok]
  congr 1
  rw [Bool.eq_iff_iff]
  simpa using marks g b is

/-! ## Short lists -/

theorem member (keys : List GlobalId) (g : GlobalId) :
    std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket GlobalId) GlobalId.Insts.CoreCmpEq ⟨keys⟩ g = ok (decide (g ∈ keys)) := by
  have := std.collections.hash.set.HashSet.contains.spec (core.borrow.Borrow.Blanket GlobalId) GlobalId.Insts.CoreCmpEq ⟨keys⟩ g id (fun _ _ => rfl) (fun _ => rfl)
  simpa using this

/-- **The set has exactly the names of the list**, if they are names of the link. A table has no answer for others, for which `contains` fails. -/
theorem slice_has {l : Slice GlobalId} {n : Std.Usize} {s : GlobalSet} (run : GlobalSet.from_slice l n = ok s) : ∀ g : GlobalId, g.val < n.val → s.contains g = ok (decide (g ∈ l.val)) := by
  unfold GlobalSet.from_slice at run
  obtain ⟨policy,_,run⟩ := bound run
  obtain ⟨b,_,run⟩ := bound run
  split at run
  · exact table_has (long_has run)
  obtain ⟨i1,one,run⟩ := bound run
  cases same one
  obtain ⟨c,two,run⟩ := bound run
  cases same two
  obtain ⟨keys,three,run⟩ := bound run
  cases same run
  intro g _
  show std.collections.hash.set.HashSet.contains _ _ keys g = _
  obtain ⟨keys⟩ := keys
  rw [member]
  congr 2
  rw [eq_iff_iff]
  unfold core.iter.traits.iterator.Iterator.collect.default std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter at three
  obtain ⟨i,into,looped⟩ := bound three
  cases same into
  refine returns (inv := fun x : core.iter.adapters.copied.Copied (core.slice.iter.Iter GlobalId) × std.collections.hash.set.HashSet GlobalId =>
      x.1.it.slice = l ∧ (g ∈ x.2.keys ↔ g ∈ l.val.take x.1.it.i)) (post := fun x => g ∈ x.keys ↔ g ∈ l.val) ?_ ⟨rfl,by simp⟩ looped
  rintro ⟨⟨it⟩,set⟩ r ⟨rfl,so⟩ body
  dsimp only at body so
  obtain ⟨⟨o,c⟩,took,body⟩ := bound body
  change core.iter.adapters.copied.IteratorCopied.next (core.iter.traits.iterator.IteratorSliceIter GlobalId) _ _ = _ at took
  unfold core.iter.adapters.copied.IteratorCopied.next at took
  obtain ⟨⟨o',it'⟩,first,is⟩ := bound took
  cases same is
  obtain ⟨kept,ended,found⟩ := PartialLoop.next_element _ first
  try dsimp only at kept ended found body
  cases o with
  | none =>
    cases same body
    rwa [List.take_of_length_le (ended rfl).1] at so
  | some k =>
    obtain ⟨⟨_,set'⟩,insert,body⟩ := bound body
    obtain ⟨_,rfl⟩ := Prod.mk.inj (same (insert.symm.trans (std.collections.hash.set.HashSet.insert.spec _ _ _ (fun _ => rfl))))
    cases same body
    obtain ⟨here,next⟩ := found k rfl
    refine ⟨kept,?_⟩
    dsimp only
    rw [next,List.take_add_one,here,Option.toList_some,List.mem_append,List.mem_singleton,← so]
    split
    · rename_i old
      exact ⟨.inl,fun h => h.elim id fun eq => eq ▸ old⟩
    · rw [List.mem_cons,or_comm]

/-- The same for `from_indices`, which takes a table also if it is not much longer than the list. -/
theorem indices_have {l : alloc.vec.Vec GlobalId} {n : Std.Usize} {s : GlobalSet} (run : GlobalSet.from_indices l n = ok s) :
    ∀ g : GlobalId, g.val < n.val → s.contains g = ok (decide (g ∈ l.val)) := by
  have view : (alloc.vec.Vec.deref l).val = l.val := by simp [alloc.vec.Vec.deref]
  rw [← view]
  unfold GlobalSet.from_indices GlobalSet.from_bounded_slice at run
  dsimp only at run
  split at run
  · obtain ⟨half,_,run⟩ := bound run
    split at run
    · exact table_has (long_has run)
    · exact slice_has run
  · exact slice_has run

/-! ## Both ways succeed -/

theorem update_ok {table : Slice Std.U8} {i : Std.Usize} (lt : i.val < table.val.length) : ∃ t, Slice.update table i 1#u8 = ok t ∧ t.val.length = table.val.length := by
  unfold Slice.update
  rw [List.getElem?_eq_getElem lt]
  exact ⟨_,rfl,by simp⟩

theorem mark_ok {table : Slice Std.U8} {g : GlobalId} (lt : g.val < table.val.length) : ∃ t, (do let i ← GlobalId.index g; Slice.update table i 1#u8) = ok t ∧ t.val.length = table.val.length := by
  obtain ⟨t,run,size⟩ := update_ok (table := table) (i := UScalar.cast .Usize g) (by simpa using lt)
  exact ⟨t,by simpa [GlobalId.index] using run,size⟩

theorem singles_end {l : Slice GlobalId} (rest : List GlobalId) : ∀ (k : Nat) (table : Slice Std.U8), l.val.drop k = rest → (∀ g ∈ rest, g.val < table.val.length) →
    ∃ t, GlobalSet.dense_from_slice_loop1 ⟨l,k⟩ table = ok t := by
  induction rest with
  | nil =>
    intro k table none_ _
    refine ⟨table,?_⟩
    unfold GlobalSet.dense_from_slice_loop1
    exact LoopRounds.last (by unfold GlobalSet.dense_from_slice_loop1.body; simp only [LoopRounds.noItem l k none_,bind_ok]; rfl)
  | cons g rest ih =>
    intro k table is few
    obtain ⟨t,mark,size⟩ := mark_ok (few g List.mem_cons_self)
    obtain ⟨after,run⟩ := ih (k+1) t (by rw [← List.drop_drop,is]; rfl) (fun g' m => size ▸ few g' (List.mem_cons_of_mem _ m))
    refine ⟨after,?_⟩
    unfold GlobalSet.dense_from_slice_loop1 at run ⊢
    refine (LoopRounds.more ?_).trans run
    unfold GlobalSet.dense_from_slice_loop1.body
    obtain ⟨i,at_,set⟩ := bound mark
    exact then_ (LoopRounds.item l k g rest is).1 (then_ at_ (then_ set rfl))

theorem array_get {T : Type} (a : Array T 8#usize) (i : Std.Usize) (lt : i.val < 8) : ∃ x, Array.index_usize a i = ok x ∧ x ∈ a.val := by
  have size : a.val.length = 8 := a.property
  have here : a.val[i.val]? = some (a.val[i.val]'(by omega)) := List.getElem?_eq_getElem (by omega)
  refine ⟨_,?_,List.mem_of_getElem? here⟩
  unfold Array.index_usize
  rw [show a[i]? = some (a.val[i.val]'(by omega)) by simp]

theorem eights_end {l : Slice (Array GlobalId 8#usize)} {n : Nat} (rest : List (Array GlobalId 8#usize)) : ∀ (k : Nat) (table : Slice Std.U8), l.val.drop k = rest → table.val.length = n →
    (∀ a ∈ rest, ∀ g ∈ a.val, g.val < n) → ∃ t, GlobalSet.dense_from_slice_loop0 ⟨l,k⟩ table = ok t ∧ t.val.length = n := by
  induction rest with
  | nil =>
    intro k table none_ size _
    refine ⟨table,?_,size⟩
    unfold GlobalSet.dense_from_slice_loop0
    exact LoopRounds.last (by unfold GlobalSet.dense_from_slice_loop0.body; simp only [LoopRounds.noItem l k none_,bind_ok]; rfl)
  | cons a rest ih =>
    intro k table is size few
    have small (g) (m : g ∈ a.val) := few a List.mem_cons_self g m
    have step (g : GlobalId) (m : g ∈ a.val) (t : Slice Std.U8) (size : t.val.length = n) : ∃ i t', GlobalId.index g = ok i ∧ Slice.update t i 1#u8 = ok t' ∧ t'.val.length = n := by
      obtain ⟨t',mark,size'⟩ := mark_ok (table := t) (g := g) (size ▸ small g m)
      obtain ⟨i,at_,set⟩ := bound mark
      exact ⟨i,t',at_,set,size' ▸ size⟩
    obtain ⟨a0,e0,m0⟩ := array_get a 0#usize (by decide)
    obtain ⟨a1,e1,m1⟩ := array_get a 1#usize (by decide)
    obtain ⟨a2,e2,m2⟩ := array_get a 2#usize (by decide)
    obtain ⟨a3,e3,m3⟩ := array_get a 3#usize (by decide)
    obtain ⟨a4,e4,m4⟩ := array_get a 4#usize (by decide)
    obtain ⟨a5,e5,m5⟩ := array_get a 5#usize (by decide)
    obtain ⟨a6,e6,m6⟩ := array_get a 6#usize (by decide)
    obtain ⟨a7,e7,m7⟩ := array_get a 7#usize (by decide)
    obtain ⟨i0,t0,at0,s0,size⟩ := step a0 m0 table size
    obtain ⟨i1,t1,at1,s1,size⟩ := step a1 m1 t0 size
    obtain ⟨i2,t2,at2,s2,size⟩ := step a2 m2 t1 size
    obtain ⟨i3,t3,at3,s3,size⟩ := step a3 m3 t2 size
    obtain ⟨i4,t4,at4,s4,size⟩ := step a4 m4 t3 size
    obtain ⟨i5,t5,at5,s5,size⟩ := step a5 m5 t4 size
    obtain ⟨i6,t6,at6,s6,size⟩ := step a6 m6 t5 size
    obtain ⟨i7,t7,at7,s7,size⟩ := step a7 m7 t6 size
    obtain ⟨after,run,done_⟩ := ih (k+1) t7 (by rw [← List.drop_drop,is]; rfl) size (fun b m => few b (List.mem_cons_of_mem _ m))
    refine ⟨after,?_,done_⟩
    unfold GlobalSet.dense_from_slice_loop0 at run ⊢
    refine (LoopRounds.more ?_).trans run
    unfold GlobalSet.dense_from_slice_loop0.body
    exact then_ (LoopRounds.item l k a rest is).1 (then_ e0 (then_ e1 (then_ e2 (then_ e3 (then_ e4 (then_ e5 (then_ e6 (then_ e7 (then_ at0 (then_ s0 (then_ at1 (then_ s1
      (then_ at2 (then_ s2 (then_ at3 (then_ s3 (then_ at4 (then_ s4 (then_ at5 (then_ s5 (then_ at6 (then_ s6 (then_ at7 (then_ s7 rfl))))))))))))))))))))))))

/-- A loop that pushes `n` zeros ends. -/
theorem zeros_end {n : Std.Usize} {body : (Std.U8 × Std.Usize) × alloc.vec.Vec Std.U8 → Result (ControlFlow ((Std.U8 × Std.Usize) × alloc.vec.Vec Std.U8) (alloc.vec.Vec Std.U8))}
    (stop : ∀ k w, k.val = 0 → body ((0#u8,k),w) = ok (.done w))
    (go : ∀ k w m w', k.val ≠ 0 → k - 1#usize = ok m → alloc.vec.Vec.push w 0#u8 = ok w' → body ((0#u8,k),w) = ok (.cont ((0#u8,m),w'))) :
    ∀ (j : Nat) (k : Std.Usize) (w : alloc.vec.Vec Std.U8), k.val = j → w.val.length+j ≤ n.val → ∃ v, loop body ((0#u8,k),w) = ok v := by
  intro j
  induction j with
  | zero => exact fun k w is _ => ⟨w,LoopRounds.last (stop k w is)⟩
  | succ j ih =>
    intro k w is room
    have max := n.hBounds
    obtain ⟨m,less,_,value⟩ := Straight.minusSize k 1#usize (by scalar_tac)
    have value : m.val = k.val-1 := value
    obtain ⟨w',push,all⟩ := Straight.result (alloc.vec.Vec.push_spec w 0#u8 (by scalar_tac))
    obtain ⟨v,run⟩ := ih m w' (by omega) (by rw [all]; simp; omega)
    exact ⟨v,(LoopRounds.more (go k w m w' (by omega) less push)).trans run⟩

/-- So does one that puts the names of a list into a set. -/
theorem set_end {l : Slice GlobalId} {body : core.iter.adapters.copied.Copied (core.slice.iter.Iter GlobalId) × std.collections.hash.set.HashSet GlobalId →
      Result (ControlFlow (core.iter.adapters.copied.Copied (core.slice.iter.Iter GlobalId) × std.collections.hash.set.HashSet GlobalId) (std.collections.hash.set.HashSet GlobalId))}
    (stop : ∀ k set, l.val.drop k = [] → body (⟨⟨l,k⟩⟩,set) = ok (.done set))
    (go : ∀ k set g rest b set', l.val.drop k = g :: rest → std.collections.hash.set.HashSet.insert GlobalId.Insts.CoreCmpEq set g = ok (b,set') →
      body (⟨⟨l,k⟩⟩,set) = ok (.cont (⟨⟨l,k+1⟩⟩,set'))) (rest : List GlobalId) :
    ∀ (k : Nat) (set : std.collections.hash.set.HashSet GlobalId), l.val.drop k = rest → ∃ s, loop body (⟨⟨l,k⟩⟩,set) = ok s := by
  induction rest with
  | nil => exact fun k set none_ => ⟨set,LoopRounds.last (stop k set none_)⟩
  | cons g rest ih =>
    intro k set is
    obtain ⟨⟨b,set'⟩,insert⟩ : ∃ r, std.collections.hash.set.HashSet.insert GlobalId.Insts.CoreCmpEq set g = ok r := ⟨_,std.collections.hash.set.HashSet.insert.spec _ _ _ fun _ => rfl⟩
    obtain ⟨s,run⟩ := ih (k+1) set' (by rw [← List.drop_drop,is]; rfl)
    exact ⟨s,(LoopRounds.more (go k set g rest b set' is insert)).trans run⟩

theorem table_made (n : Std.Usize) : ∃ v : alloc.vec.Vec Std.U8, core.iter.traits.iterator.Iterator.collect.default
    (core.iter.sources.repeat_n.RepeatN.Insts.CoreIterTraitsIteratorIterator core.clone.CloneU8) (alloc.rcs.arc.ArcSlice.Insts.CoreIterTraitsCollectFromIterator Std.U8) (0#u8,n) =
      ok (alloc.vec.Vec.deref v) := by
  unfold core.iter.traits.iterator.Iterator.collect.default alloc.rcs.arc.ArcSlice.Insts.CoreIterTraitsCollectFromIterator
    alloc.rcs.arc.ArcSlice.Insts.CoreIterTraitsCollectFromIterator.from_iter
  have next (k : Std.Usize) : core.iter.sources.repeat_n.RepeatN.Insts.CoreIterTraitsIteratorIterator.next core.clone.CloneU8 (0#u8,k) =
    if k.val = 0 then ok (none,(0#u8,k)) else (do let n ← k - 1#usize; ok (some 0#u8,(0#u8,n))) := rfl
  refine (fun h => ⟨h.choose,then_ (a := (0#u8,n)) rfl (then_ h.choose_spec rfl)⟩) (zeros_end (n := n) ?_ ?_ n.val n (alloc.vec.Vec.new Std.U8) rfl (by simp))
  · exact fun k w is => then_ ((next k).trans (ite_eq_left is)) rfl
  · exact fun k w m w' is less push => then_ ((next k).trans ((ite_eq_right is).trans (then_ less rfl))) (then_ push rfl)

theorem long_made {l : Slice GlobalId} {n : Std.Usize} (few : ∀ g ∈ l.val, g.val < n.val) : ∃ s, GlobalSet.dense_from_slice l n = ok s := by
  obtain ⟨v,made⟩ := table_made n
  obtain ⟨⟨⟨groups,tail⟩,b⟩,cut,_,_,_,_,whole,_⟩ := Straight.result (core.slice.Slice.as_chunks_mut.spec 8#usize l (by decide))
  obtain ⟨_,cut,again⟩ := bound cut
  cases (Prod.mk.inj (same again)).1
  dsimp only at whole
  have size : (alloc.vec.Vec.deref v).val.length = n.val := by have := congrArg List.length (zeros made); simpa using this
  obtain ⟨t,first,size⟩ := eights_end groups.val 0 (alloc.vec.Vec.deref v) rfl size fun a m g m' => few g (by rw [← whole]; exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,m,m'⟩))
  obtain ⟨t',last⟩ := singles_end tail.val 0 t rfl fun g m => size ▸ few g (by rw [← whole]; exact List.mem_append_right _ m)
  refine ⟨.Dense t',?_⟩
  unfold GlobalSet.dense_from_slice
  exact then_ (a := (0#u8,n)) rfl (then_ made (then_ (a := (some (alloc.vec.Vec.deref v),_)) rfl (then_ (a := (alloc.vec.Vec.deref v,_)) rfl
    (then_ cut (then_ (a := ⟨groups,0⟩) rfl (then_ first (then_ (a := ⟨tail,0⟩) rfl (then_ last rfl))))))))

/-- **Bald gets a set for every list of names of the link.** -/
theorem slice_made {l : Slice GlobalId} {n : Std.Usize} (few : ∀ g ∈ l.val, g.val < n.val) : ∃ s, GlobalSet.from_slice l n = ok s := by
  unfold GlobalSet.from_slice
  obtain ⟨policy,known⟩ : ∃ p, bald_performance_policy.symbols.PRODUCTION = ok p := by
    obtain ⟨m,shift,_⟩ := Straight.sizeOne 18#i32 (by decide)
    exact ⟨_,by unfold bald_performance_policy.symbols.PRODUCTION; exact then_ shift rfl⟩
  obtain ⟨b,chosen⟩ : ∃ b, bald_performance_policy.symbols.SymbolPolicy.dense_global_set policy (Slice.len l) = ok b := ⟨_,rfl⟩
  suffices ∃ s, (if b then GlobalSet.dense_from_slice l n else _) = ok s from this.imp fun s run => then_ known (then_ chosen run)
  cases b with
  | true => exact long_made few
  | false =>
    suffices ∃ s, core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorCopied (core.iter.traits.iterator.IteratorSliceIter GlobalId) GlobalId.Insts.CoreMarkerCopy)
        (std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator GlobalId.Insts.CoreCmpEq GlobalId.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault) ⟨⟨l,0⟩⟩ = ok s from
      this.elim fun s run => ⟨.Sparse s,then_ (a := ⟨l,0⟩) rfl (then_ (a := ⟨⟨l,0⟩⟩) rfl (then_ run rfl))⟩
    unfold core.iter.traits.iterator.Iterator.collect.default std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator
      std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter
    have next (k : Nat) : core.iter.adapters.copied.IteratorCopied.next (core.iter.traits.iterator.IteratorSliceIter GlobalId) GlobalId.Insts.CoreMarkerCopy ⟨⟨l,k⟩⟩ =
      (do let (x,i) ← core.slice.iter.IteratorSliceIter.next ⟨l,k⟩; ok (x,⟨i⟩)) := rfl
    refine (fun h => ⟨h.choose,then_ (a := ⟨⟨l,0⟩⟩) rfl h.choose_spec⟩) (set_end (l := l) ?_ ?_ l.val 0 ⟨[]⟩ rfl)
    · exact fun k set is => then_ ((next k).trans (then_ (LoopRounds.noItem l k is) rfl)) rfl
    · exact fun k set g rest b set' is insert => then_ ((next k).trans (then_ (LoopRounds.item l k g rest is).1 rfl)) (then_ insert rfl)

theorem indices_made {l : alloc.vec.Vec GlobalId} {n : Std.Usize} (few : ∀ g ∈ l.val, g.val < n.val) : ∃ s, GlobalSet.from_indices l n = ok s := by
  have view : (alloc.vec.Vec.deref l).val = l.val := by simp [alloc.vec.Vec.deref]
  rw [← view] at few
  unfold GlobalSet.from_indices GlobalSet.from_bounded_slice
  dsimp only
  obtain ⟨half,run,_⟩ := UScalar.div_spec n (y := 2#usize) (by decide)
  split
  · rw [show n / 2#usize = ok half from run,bind_ok]
    split
    · exact long_made few
    · exact slice_made few
  · exact slice_made few

#print axioms slice_has
#print axioms indices_have
#print axioms slice_made
#print axioms indices_made
end GlobalSets
