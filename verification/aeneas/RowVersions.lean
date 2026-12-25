import Renumbered

/-! `.gnu.version` after a relink made `.dynsym` again: each symbol keeps its version. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_dynsym
open PartialLoop (Gives)
open YieldLoop (along)
namespace RowVersions

abbrev Pair := Array Std.U8 2#usize

/-- The version of the row that comes from old row `i`. -/
def Same (old : Slice Pair) (i : Std.Usize) (v : Pair) : Prop := old.val[i.val]? = some v

/-- The version of an exported name. One that the patch adds has the base version. -/
def Exported (old : Slice Pair) (e : Entry) (v : Pair) : Prop := match e.old with
  | some i => Same old i v
  | none => v.val = [1#u8,0#u8]

theorem taken {α : Type} {v : Slice α} {i : Std.Usize} : Gives (Slice.index_usize v i) fun x => v.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have : y = x := by simpa using ran
    simpa [this] using eq

theorem start {α : Type} {s : Slice α} : Gives (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s) fun it => it = ⟨s,0⟩ := by
  intro it ran
  simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using ran.symm

/-- A loop that pushes what `m` says of each element. -/
theorem pushes {α : Type} (s : Slice α) (m : α → Result Pair) (v0 : alloc.vec.Vec Pair)
    {body : core.slice.iter.Iter α × alloc.vec.Vec Pair → Result (ControlFlow (core.slice.iter.Iter α × alloc.vec.Vec Pair) (alloc.vec.Vec Pair))}
    (more : ∀ i j x v, core.slice.iter.IteratorSliceIter.next i = ok (some x,j) →
      body (i,v) = do let a ← m x; let v1 ← alloc.vec.Vec.push v a; ok (cont (j,v1)))
    (stop : ∀ i j v, core.slice.iter.IteratorSliceIter.next i = ok (none,j) → body (i,v) = ok (done v)) :
    Gives (loop body (⟨s,0⟩,v0)) fun v => ∃ ys, v.val = v0.val ++ ys ∧ List.Forall₂ (fun x y => m x = ok y) s.val ys := by
  refine along (core.iter.traits.iterator.Iterator.Yields.ofSlice s 0) (fun i (v : alloc.vec.Vec Pair) => (i,v))
    (fun before v => ∃ ys, v.val = v0.val ++ ys ∧ List.Forall₂ (fun x y => m x = ok y) before ys) ?_ ?_ ⟨[],by simp,.nil⟩
  · rintro i j x v before next _ ⟨ys,is,all_⟩
    rw [more i j x v next]
    refine Gives.step fun a one => Gives.step fun v1 push => Gives.ret ⟨v1,rfl,ys ++ [a],?_,List.rel_append all_ (.cons one .nil)⟩
    rw [PartialLoop.pushed _ push,is,List.append_assoc]
  · rintro i j v next ⟨ys,is,all_⟩
    rw [stop i j v next]
    exact Gives.ret ⟨ys,is,by simpa using all_⟩

/-- **The versions of the new rows**, in their order: the old rows that stay, the imports that the patch adds, and the exports. -/
theorem versions_exact (old : Slice Pair) (stay : Slice Std.Usize) (imported : Slice (bald_elf_replace_elf.Symbol × Std.U16))
    (entries : Slice Entry) : Gives (symbol_versions old stay imported entries) fun v => ∃ xs ys zs, v.val = xs ++ ys ++ zs ∧
      List.Forall₂ (Same old) stay.val xs ∧ List.Forall₂ (fun p v => v = core.num.U16.to_le_bytes p.2) imported.val ys ∧
        List.Forall₂ (Exported old) entries.val zs := by
  unfold symbol_versions
  refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun it s => Gives.step fun v1 one => Gives.step fun it' s' => Gives.step fun v2 two =>
    Gives.step fun it'' s'' => ?_
  obtain rfl := start _ s
  obtain rfl := start _ s'
  obtain rfl := start _ s''
  obtain ⟨xs,is1,all1⟩ := pushes stay (fun i => Slice.index_usize old i) _ (fun i j x v next => by simp only [symbol_versions_loop0.body,next,bind_ok,uncurry]) (fun i j v next => by simp only [symbol_versions_loop0.body,next,bind_ok,uncurry]) v1 one
  obtain ⟨ys,is2,all2⟩ := pushes imported (fun p => lift (core.num.U16.to_le_bytes p.2)) _ (fun i j x v next => by simp only [symbol_versions_loop1.body,next,bind_ok,uncurry]) (fun i j v next => by simp only [symbol_versions_loop1.body,next,bind_ok,uncurry]) v2 two
  refine (pushes entries (fun e => core.option.Option.map_or symbol_versions.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU82
    e.old (Array.make 2#usize [1#u8,0#u8]) old) v2 (fun i j x v next => by simp only [symbol_versions_loop2.body,next,bind_ok,uncurry])
    (fun i j v next => by simp only [symbol_versions_loop2.body,next,bind_ok,uncurry])).imp fun v ⟨zs,is3,all3⟩ => ?_
  refine ⟨xs,ys,zs,by rw [is3,is2,is1]; simp [alloc.vec.Vec.with_capacity],all1.imp fun _ _ h => taken _ h,
    all2.imp fun _ _ h => (YieldLoop.same_value h).symm,all3.imp fun e v h => ?_⟩
  unfold Exported
  cases is : e.old with
  | none => rw [is] at h; simp [YieldLoop.same_value h.symm,Array.make]
  | some i => rw [is] at h; exact taken _ h

/-- **Each symbol keeps its version.** An old symbol that is in the new table has the version there that it had. -/
theorem keeps_version (old : Slice Pair) (count named exported : Std.Usize) (stay : Slice Std.Usize)
    (imported : Slice (bald_elf_replace_elf.Symbol × Std.U16)) (entries : Slice Entry) (small : exported.val + entries.val.length ≤ 2^32)
    (first : exported.val = stay.val.length + imported.val.length) {index : alloc.vec.Vec Std.U32} {v : alloc.vec.Vec Pair}
    (numbers : symbol_indices count named stay exported entries = ok (some index))
    (versions : symbol_versions old stay imported entries = ok v) (i : Nat) (small : i < count.val) :
    ∃ x, index.val[i]? = some x ∧ (x = 4294967295#u32 ∨ v.val[x.val]? = old.val[i]?) := by
  obtain ⟨x,at_,where_⟩ := (Renumbered.numbers_exact count named exported stay entries (by assumption) (by omega) _ numbers index rfl).2.1 i small
  refine ⟨x,at_,where_.symm.imp (·.1) fun row => ?_⟩
  obtain ⟨xs,ys,zs,is,one,two,three⟩ := versions_exact old stay imported entries v versions
  let Fits (o : Option Nat) (v : Pair) : Prop := ∀ i, o = some i → old.val[i]? = some v
  have blank : ∀ (l : List (bald_elf_replace_elf.Symbol × Std.U16)) (ys : List Pair), List.Forall₂ (fun p v => v = core.num.U16.to_le_bytes p.2) l ys →
      List.Forall₂ Fits (List.replicate l.length none) ys := by
    intro l ys h
    induction h with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (by simp [Fits]) ih
  have all_ : List.Forall₂ Fits (Renumbered.rows stay.val (exported.val - stay.val.length) entries.val) v.val := by
    rw [is,Renumbered.rows,show exported.val - stay.val.length = imported.val.length by omega]
    refine List.rel_append (List.rel_append ?_ (blank _ _ two)) ?_
    · rw [List.forall₂_map_left_iff]
      exact one.imp fun i v h => by rintro _ ⟨rfl⟩; exact h
    · rw [List.forall₂_map_left_iff]
      refine three.imp fun e v h => ?_
      intro i eq
      unfold Exported at h
      cases old_ : e.old with
      | none => rw [old_] at eq; cases eq
      | some k => rw [old_] at eq h; obtain rfl := Option.some.inj eq; exact h
  obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp row
  have lt' : x.val < v.val.length := all_.length_eq ▸ lt
  have := all_.get lt lt' i (by simpa using at_)
  rw [this,List.getElem?_eq_getElem lt']; rfl

#print axioms versions_exact
#print axioms keeps_version
end RowVersions
