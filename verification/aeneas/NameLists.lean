import NameShard

/-! The provider lists of the finished table. While a shard fills, a list belongs to a name's hash and length. The table keeps it
under the number of the name's entry instead, and joins the lists of all shards. -/
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_lazy_shard
open bald_resolve_lazy_shard.bald_resolve_lazy_providers bald_resolve_lazy_shard.bald_resolve_scan_order
open NameOrdinals (label)
open NameRow (Key key)
open NameShard (Filled row)
namespace NameLists
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Item := Std.Usize × Slice Provider

private theorem same_exact (k : Key) (x : LazyEntry) :
    lists.closure.Insts.CoreOpsFunctionFnMutTupleShared3LazyEntryBool.call_mut k x = ok (decide (key x = k), k) :=
  NameShard.same_exact k x

theorem find_exact (t : List LazyEntry) (k : Key) :
    hashbrown_1.table.HashTable.find allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
      lists.closure.Insts.CoreOpsFunctionFnMutTupleShared3LazyEntryBool t k.1 k = ok (t.find? fun x => decide (key x = k)) := by
  unfold hashbrown_1.table.HashTable.find
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (lists.closure.Insts.CoreOpsFunctionFnMutTupleShared3LazyEntryBool.call_mut k x >>= fun r =>
      if r.1 then ok (some x) else hashbrown_1.table.HashTable.find.find lists.closure.Insts.CoreOpsFunctionFnMutTupleShared3LazyEntryBool t r.2) = _
    refine (Straight.pass (same_exact k x) _).trans ?_
    by_cases h : key x = k
    · simp [h]
    · simpa [h] using ih

private theorem unroll_lists (names : List LazyEntry) (it : List (Key × alloc.vec.Vec Provider)) (acc : alloc.vec.Vec Item) :
    lists_loop it names acc = (do
      let r ← lists_loop.body names it acc
      match r with
      | cont x => lists_loop x.1 names x.2
      | done r => ok r) := by
  unfold lists_loop
  rw [loop.eq_def]
  refine congrArg (lists_loop.body names it acc >>= ·) (funext fun r => ?_)
  cases r <;> rfl

/-- One list, moved from its name to the entry of the name. -/
def Moved (names : List LazyEntry) (p : Key × alloc.vec.Vec Provider) (i : Item) : Prop :=
  i.2.val = p.2.val ∧ ∃ e ∈ names, key e = p.1 ∧ i.1.val = label e.ordinal

private theorem moves (names : List LazyEntry) (rest : List (Key × alloc.vec.Vec Provider)) : ∀ (acc : alloc.vec.Vec Item),
    (∀ p ∈ rest, p.1 ∈ names.map key) → acc.val.length + rest.length ≤ Usize.max →
    ∃ out new, lists_loop rest names acc = ok out ∧ out.val = acc.val ++ new ∧ List.Forall₂ (Moved names) rest new := by
  induction rest with
  | nil =>
    intro acc _ _
    refine ⟨acc, [], ?_, by simp, .nil⟩
    rw [unroll_lists]
    refine (Straight.pass (x := done acc) ?_ _).trans rfl
    unfold lists_loop.body
    exact (Straight.pass (x := (none, [])) rfl _).trans rfl
  | cons p rest ih =>
    intro acc known room
    obtain ⟨k, v⟩ := p
    simp only [List.length_cons] at room
    obtain ⟨e, he, ek⟩ : ∃ e, names.find? (fun x => decide (key x = k)) = some e ∧ key e = k := by
      cases h : names.find? (fun x => decide (key x = k)) with
      | none =>
        obtain ⟨x, hx, ex⟩ := List.mem_map.mp (known (k, v) (by simp))
        have := List.find?_eq_none.mp h x hx
        simp [ex] at this
      | some e => exact ⟨e, rfl, by simpa using List.find?_some h⟩
    obtain ⟨n, keyRun, en⟩ := NameOrdinals.key_exact e.ordinal
    obtain ⟨b, boxRun, eb⟩ := Straight.result (alloc.vec.Vec.into_boxed_slice.spec v)
    obtain ⟨next, push, ep⟩ := Straight.result (alloc.vec.Vec.push_spec acc (n, b) (by show acc.val.length < _; omega))
    obtain ⟨out, new, run, eo, all⟩ := ih next (fun q hq => known q (List.mem_cons_of_mem _ hq)) (by rw [ep]; simp; omega)
    refine ⟨out, (n, b) :: new, ?_, by rw [eo, ep]; simp, .cons ⟨eb, e, List.mem_of_find?_eq_some he, ek, en⟩ all⟩
    rw [unroll_lists]
    refine (Straight.pass (x := cont (rest, next)) ?_ _).trans run
    unfold lists_loop.body
    refine (Straight.pass (x := (some (k, v), rest)) rfl _).trans ?_
    refine (Straight.pass ((find_exact names k).trans (congrArg ok he)) _).trans ?_
    refine (Straight.pass keyRun _).trans ((Straight.pass boxRun _).trans ?_)
    exact (Straight.pass push _).trans rfl

/-- The lists of a shard: each name that several archives have has its list under the number of its entry, and nothing else has one. -/
structure Listing (s : Shard) (ls : List Item) : Prop where
  has : ∀ e ∈ s.names, ∀ v, row s (key e) = some v → ∃ i ∈ ls, i.1.val = label e.ordinal ∧ i.2.val = v.val
  from_ : ∀ i ∈ ls, ∃ e ∈ s.names, i.1.val = label e.ordinal ∧ ∃ v, row s (key e) = some v ∧ i.2.val = v.val
  once : (ls.map (·.1.val)).Nodup

theorem row_mem {s : Shard} (once : (s.providers.entries.map (·.1)).Nodup) (k : Key) (v : alloc.vec.Vec Provider) :
    row s k = some v ↔ (k, v) ∈ s.providers.entries := by
  unfold row
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have : k = p.1 := by simpa using List.find?_some hp
    rw [this]; exact List.mem_of_find?_eq_some hp
  · intro h
    cases f : s.providers.entries.find? (fun e => decide (k = e.1)) with
    | none => have := List.find?_eq_none.mp f _ h; simp at this
    | some p =>
      have e : k = p.1 := by simpa using List.find?_some f
      have := List.inj_on_of_nodup_map once (List.mem_of_find?_eq_some f) h e.symm
      rw [this]; rfl

theorem Filled.number {o : ScanOrder} {ds : List Definition} {s : Shard} {slots : List (Option Metadata)} (f : Filled o ds s slots)
    {x y : LazyEntry} (hx : x ∈ s.names) (hy : y ∈ s.names) (e : label x.ordinal = label y.ordinal) : x = y := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
  have := (f.at_ i x hi).1
  have := (f.at_ j y hj).1
  have : i = j := by omega
  subst this
  exact Option.some.inj (hi.symm.trans hj)

theorem lists_exact {o : ScanOrder} {ds : List Definition} {s : Shard} {slots : List (Option Metadata)} (f : Filled o ds s slots)
    (room : s.providers.entries.length ≤ Usize.max) : ∃ ls, lists s.names s.providers = ok ls ∧ Listing s ls.val := by
  let items := (core.slice.Slice.ties s.providers.entries).val
  have perm : items.Perm s.providers.entries := (core.slice.Slice.ties s.providers.entries).property
  have known : ∀ p ∈ items, p.1 ∈ s.names.map key := by
    intro p hp
    by_contra c
    have := (row_mem f.lists p.1 p.2).mpr (perm.mem_iff.mp hp)
    rw [f.bare _ c] at this
    cases this
  obtain ⟨n, len⟩ : ∃ n, std.collections.hash.map.HashMap.len s.providers = ok n :=
    ⟨_, by unfold std.collections.hash.map.HashMap.len; rw [dite_eq_left room]⟩
  have empty : (alloc.vec.Vec.with_capacity Item n).val = [] := by simp [alloc.vec.Vec.with_capacity]
  obtain ⟨out, new, run, eo, all⟩ := moves s.names items (alloc.vec.Vec.with_capacity Item n) known (by
    rw [perm.length_eq, empty]; simpa using room)
  have eo : out.val = new := by rw [eo, empty]; rfl
  obtain ⟨same_length, each⟩ := List.forall₂_iff_get.mp all
  refine ⟨out, ?_, ?_⟩
  · unfold lists
    refine (Straight.pass len _).trans ?_
    exact (Straight.pass (x := items) rfl _).trans run
  · rw [eo]
    refine ⟨fun e he v hv => ?_, fun i hi => ?_, ?_⟩
    · have hp := perm.mem_iff.mpr ((row_mem f.lists _ _).mp hv)
      obtain ⟨n, hn, en⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨same, x, hx, ex, ei⟩ := each n hn (same_length ▸ hn)
      simp only [List.get_eq_getElem, en] at same ex ei
      have : x = e := by
        obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp hx
        obtain ⟨b, hb⟩ := List.mem_iff_getElem?.mp he
        by_contra c
        have ne : a ≠ b := fun h => c (Option.some.inj (ha.symm.trans (h ▸ hb)))
        exact f.apart hb ha ne ex
      exact ⟨_, List.getElem_mem (same_length ▸ hn), this ▸ ei, same⟩
    · obtain ⟨n, hn, en⟩ := List.mem_iff_getElem.mp hi
      obtain ⟨same, x, hx, ex, ei⟩ := each n (same_length ▸ hn) hn
      simp only [List.get_eq_getElem, en] at same ex ei
      refine ⟨x, hx, ei, _, (row_mem f.lists _ _).mpr ?_, same⟩
      rw [ex]
      exact perm.mem_iff.mp (List.getElem_mem (same_length ▸ hn))
    · have once : (items.map (·.1)).Nodup := (perm.map _).nodup_iff.mpr f.lists
      rw [List.nodup_iff_injective_get]
      intro a b e
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      simp only [List.length_map] at ha hb
      simp only [List.get_eq_getElem, List.getElem_map] at e
      obtain ⟨-, x, hx, ex, ei⟩ := each a (same_length ▸ ha) ha
      obtain ⟨-, y, hy, ey, ej⟩ := each b (same_length ▸ hb) hb
      simp only [List.get_eq_getElem] at ex ei ey ej
      have xy := Filled.number f hx hy (by omega)
      have : (items.map (·.1))[a]'(by simpa [same_length] using ha) = (items.map (·.1))[b]'(by simpa [same_length] using hb) := by
        rw [List.getElem_map, List.getElem_map, ← ex, ← ey, xy]
      exact Fin.ext ((List.Nodup.getElem_inj_iff once).mp this)

/-! The lists of all shards. -/

/-- The list under a number. -/
def under (m : std.collections.hash.map.HashMap Std.Usize (Slice Provider)) (k : Std.Usize) : Option (Slice Provider) :=
  (m.entries.find? fun e => decide (k = e.1)).map Prod.snd

variable {σ : Type} [Foreign σ] [Calls σ]

/-- Later entries replace earlier ones. -/
def fold (l : List Item) (g : Std.Usize → Option (Slice Provider)) : Std.Usize → Option (Slice Provider) :=
  l.foldl (fun g p q => if q = p.1 then some p.2 else g q) g

private theorem fold_mem (l : List Item) (once : (l.map (·.1)).Nodup) : ∀ (g : Std.Usize → Option (Slice Provider)) k v,
    fold l g k = some v ↔ (k, v) ∈ l ∨ (k ∉ l.map (·.1) ∧ g k = some v) := by
  induction l with
  | nil => intro g k v; simp [fold]
  | cons p l ih =>
    intro g k v
    rw [List.map_cons, List.nodup_cons] at once
    refine (ih once.2 _ k v).trans ?_
    obtain ⟨a, b⟩ := p
    by_cases h : k = a
    · subst h
      have out : (k, v) ∉ l := fun c => once.1 (List.mem_map_of_mem (f := (·.1)) c)
      simp only [out, once.1, not_false_eq_true, ite_true, List.map_cons, List.mem_cons, Prod.mk.injEq, true_and, or_false,
        not_true_eq_false, false_and, false_or, Option.some.injEq]
      exact ⟨Eq.symm, Eq.symm⟩
    · simp [h]

private theorem insert_exact (m : std.collections.hash.map.HashMap Std.Usize (Slice Provider)) (k : Std.Usize) (v : Slice Provider) :
    ∃ old next, std.collections.hash.map.HashMap.insert core.cmp.EqUsize (Usize.Insts.CoreHashHash (σ := σ))
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = ok (old, next) ∧
      ∀ q, under next q = if q = k then some v else under m q := by
  have look := std.collections.hash.map.HashMap.get.spec (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize m k
    id (fun _ _ => rfl) (fun x => rfl)
  refine ⟨_, ⟨(k, v) :: m.entries⟩, Straight.pass look _, fun q => ?_⟩
  by_cases h : q = k <;> simp [under, h]

private theorem next_item {T : Type} (it : alloc.vec.into_iter.IntoIter T) :
    ∃ rest : alloc.vec.into_iter.IntoIter T, alloc.vec.into_iter.IteratorIntoIter.next it = ok (alloc.vec.Vec.val it |>.head?, rest) ∧
      alloc.vec.Vec.val rest = (alloc.vec.Vec.val it).tail := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i h; exact ⟨it, by simp [h], by simp [h]⟩
  · rename_i x xs h
    refine ⟨_, congrArg (fun y => ok (y, _)) (congrArg List.head? h).symm, ?_⟩
    exact (alloc.vec.Vec.from_val _ _).trans (congrArg List.tail h).symm

private theorem unroll_inner (it : alloc.vec.into_iter.IntoIter Item) (m : std.collections.hash.map.HashMap Std.Usize (Slice Provider)) :
    joined_loop0_loop0 (σ := σ) it m = (do
      let r ← joined_loop0_loop0.body (σ := σ) it m
      match r with
      | cont x => joined_loop0_loop0 (σ := σ) x.1 x.2
      | done r => ok r) := by
  unfold joined_loop0_loop0
  rw [loop.eq_def]
  refine congrArg (joined_loop0_loop0.body it m >>= ·) (funext fun r => ?_)
  cases r <;> rfl

private theorem inner (rest : List Item) : ∀ (it : alloc.vec.into_iter.IntoIter Item) m, alloc.vec.Vec.val it = rest →
    ∃ out, joined_loop0_loop0 (σ := σ) it m = ok out ∧ under out = fold rest (under m) := by
  induction rest with
  | nil =>
    intro it m e
    obtain ⟨next, run, -⟩ := next_item it
    rw [e] at run
    refine ⟨m, ?_, rfl⟩
    rw [unroll_inner]
    refine (Straight.pass (x := done m) ?_ _).trans rfl
    unfold joined_loop0_loop0.body
    exact (Straight.pass run _).trans rfl
  | cons p rest ih =>
    intro it m e
    obtain ⟨next, run, tail⟩ := next_item it
    rw [e] at run tail
    obtain ⟨old, m', put, reads⟩ := insert_exact (σ := σ) m p.1 p.2
    obtain ⟨out, go, is⟩ := ih next m' tail
    refine ⟨out, ?_, by rw [is, show under m' = _ from funext reads]; rfl⟩
    rw [unroll_inner]
    refine (Straight.pass (x := cont (next, m')) ?_ _).trans go
    unfold joined_loop0_loop0.body
    refine (Straight.pass run _).trans ?_
    exact (Straight.pass put _).trans rfl

private theorem unroll_outer (it : alloc.vec.into_iter.IntoIter (alloc.vec.Vec Item)) (m : std.collections.hash.map.HashMap Std.Usize (Slice Provider)) :
    joined_loop0 (σ := σ) it m = (do
      let r ← joined_loop0.body (σ := σ) it m
      match r with
      | cont x => joined_loop0 (σ := σ) x.1 x.2
      | done r => ok r) := by
  unfold joined_loop0
  rw [loop.eq_def]
  refine congrArg (joined_loop0.body it m >>= ·) (funext fun r => ?_)
  cases r <;> rfl

private theorem outer (rest : List (alloc.vec.Vec Item)) : ∀ (it : alloc.vec.into_iter.IntoIter (alloc.vec.Vec Item)) m, alloc.vec.Vec.val it = rest →
    ∃ out, joined_loop0 (σ := σ) it m = ok out ∧ under out = fold (rest.flatMap (·.val)) (under m) := by
  induction rest with
  | nil =>
    intro it m e
    obtain ⟨next, run, -⟩ := next_item it
    rw [e] at run
    refine ⟨m, ?_, rfl⟩
    rw [unroll_outer]
    refine (Straight.pass (x := done m) ?_ _).trans rfl
    unfold joined_loop0.body
    exact (Straight.pass run _).trans rfl
  | cons p rest ih =>
    intro it m e
    obtain ⟨next, run, tail⟩ := next_item it
    rw [e] at run tail
    obtain ⟨m', put, reads⟩ := inner (σ := σ) p.val p m rfl
    obtain ⟨out, go, is⟩ := ih next m' tail
    refine ⟨out, ?_, by rw [is, reads, List.flatMap_cons, fold, fold, fold, List.foldl_append]⟩
    rw [unroll_outer]
    refine (Straight.pass (x := cont (next, m')) ?_ _).trans go
    unfold joined_loop0.body
    refine (Straight.pass run _).trans ?_
    refine (Straight.pass (x := p) rfl _).trans ?_
    exact (Straight.pass put _).trans rfl

/-- The finished map has every list of every shard. -/
theorem joined_exact (shards : alloc.vec.Vec (alloc.vec.Vec Item)) (count : Std.Usize)
    (once : ((shards.val.flatMap (·.val)).map (·.1)).Nodup) :
    ∃ m, joined (σ := σ) shards count = ok m ∧ ∀ k v, under m k = some v ↔ (k, v) ∈ shards.val.flatMap (·.val) := by
  obtain ⟨m, run, is⟩ := outer (σ := σ) shards.val shards ⟨[]⟩ rfl
  refine ⟨m, ?_, fun k v => ?_⟩
  · unfold joined
    refine (Straight.pass (x := ()) rfl _).trans ?_
    refine (Straight.pass (x := (⟨[]⟩ : std.collections.hash.map.HashMap Std.Usize (Slice Provider))) rfl _).trans ?_
    exact (Straight.pass (x := shards) rfl _).trans run
  · rw [is, fold_mem _ once]
    simp [under]

#print axioms lists_exact
#print axioms joined_exact
end NameLists
