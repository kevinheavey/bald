import NameRow

/-! `Shard::add` for the names that archive members define. Every name has one entry, and the entry has what `NameRow.Named`
says of all its definitions so far. Members come in the order of the inputs. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_shard
open bald_resolve_lazy_shard.bald_resolve_lazy_providers bald_resolve_lazy_shard.bald_resolve_scan_order
open bald_resolve_lazy_shard.bald_resolve_lazy_buffers
open NameHeads (rows Rowed)
open NameOrdinals (label)
open NameProviders (number start view)
open NameRow (Key key Named firm)
namespace NameShard
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def named (d : Definition) : Key := (d.confirm, d.name_len)

/-- The definitions of one name, in order: the member's number, and whether it is real. -/
def about (ds : List Definition) (k : Key) : List (Nat × Bool) := (ds.filter fun d => decide (named d = k)).map fun d => (number d.member, d.real)

theorem about_snoc (ds : List Definition) (d : Definition) (k : Key) :
    about (ds ++ [d]) k = if named d = k then about ds k ++ [(number d.member, d.real)] else about ds k := by
  unfold about
  by_cases h : named d = k <;> simp [List.filter_append, h]

/-- The providers of a name that several archives have. -/
def row (s : Shard) (k : Key) : Option (alloc.vec.Vec Provider) := (s.providers.entries.find? fun e => decide (k = e.1)).map Prod.snd

/-- The shard after the definitions `ds`. -/
structure Filled (o : ScanOrder) (ds : List Definition) (s : Shard) (slots : List (Option Metadata)) : Prop where
  once : (s.names.map key).Nodup
  used : s.used.val = s.names.length
  lists : (s.providers.entries.map (·.1)).Nodup
  few : s.names.length ≤ ds.length
  known : ∀ k, k ∈ s.names.map key ↔ ∃ d ∈ ds, named d = k
  bare : ∀ k, k ∉ s.names.map key → row s k = none
  at_ : ∀ n e, s.names[n]? = some e → label e.ordinal = s.start.val + n + 1 ∧
    ∃ md, slots[n]? = some (some md) ∧ Named o (about ds (key e)) e.ordinal md (row s (key e))

/-- `later` has the definers of each name after its first member, unless it was dropped. -/
def Later (ds : List Definition) (s : Shard) : Prop := ∀ l, s.later.list = some l →
  (∀ p ∈ l.val, p.1.val ≤ s.start.val + s.names.length) ∧
    ∀ (n : Nat) e, s.names[n]? = some e → (l.val.filter fun p => decide (p.1.val = label e.ordinal)).map (·.2.val) =
      ((about ds (key e)).map (·.1)).filter fun m => decide (((about ds (key e)).map (·.1)).head? ≠ some m)

theorem note_exact (l : LaterDefiners) (n m : Std.Usize) : ∃ l', l.note n m = ok l' ∧ l'.limit = l.limit ∧
    ∀ v', l'.list = some v' → ∃ v, l.list = some v ∧ v'.val = v.val ++ [(n, m)] := by
  unfold LaterDefiners.note
  cases h : l.list with
  | none => exact ⟨l, rfl, rfl, fun v' e => by rw [h] at e; cases e⟩
  | some v =>
    by_cases room : alloc.vec.Vec.len v < l.limit
    · obtain ⟨w, run, e⟩ := Straight.result (alloc.vec.Vec.push_spec v (n, m) (by
        have : v.val.length < l.limit.val := room
        have : l.limit.val ≤ Usize.max := by scalar_tac
        show v.val.length < _; omega))
      refine ⟨{ l with list := some w }, ?_, rfl, fun v' ev => ⟨v, rfl, ?_⟩⟩
      · simp only [room, ite_true]
        exact Straight.pass run _
      · cases ev; exact e
    · refine ⟨{ l with list := none }, ?_, rfl, fun v' ev => by cases ev⟩
      simp only [room, ite_false]

theorem same_exact (k : Key) (x : LazyEntry) :
    Shard.add.closure.Insts.CoreOpsFunctionFnMutTupleShared5LazyEntryBool.call_mut k x = ok (decide (key x = k), k) := by
  obtain ⟨c, n⟩ := k
  have cast : (UScalar.cast .Usize x.name_len = UScalar.cast .Usize n) ↔ x.name_len = n := by
    rw [UScalar.eq_equiv, UScalar.eq_equiv]
    exact iff_of_eq (by rw [Std.U32.cast_Usize_val_eq, Std.U32.cast_Usize_val_eq])
  unfold Shard.add.closure.Insts.CoreOpsFunctionFnMutTupleShared5LazyEntryBool.call_mut LazyEntry.matches bald_resolve_types.same_name
  by_cases h : x.confirm = c <;> by_cases g : x.name_len = n <;> simp [lift, key, h, g, cast] <;> rfl

private theorem split_exact (k : Key) (rest : List LazyEntry) : ∀ before : List LazyEntry,
    ∃ res, hashbrown_1.table.HashTable.entry.split Shard.add.closure.Insts.CoreOpsFunctionFnMutTupleShared5LazyEntryBool before rest k = ok res ∧
      match res with
      | some (a, x, b) => before ++ rest = a ++ x :: b ∧ key x = k
      | none => ∀ x ∈ rest, key x ≠ k := by
  induction rest with
  | nil => exact fun before => ⟨none, rfl, by simp⟩
  | cons x rest ih =>
    intro before
    by_cases h : key x = k
    · refine ⟨some (before, x, rest), ?_, rfl, h⟩
      change (Shard.add.closure.Insts.CoreOpsFunctionFnMutTupleShared5LazyEntryBool.call_mut k x >>= fun r =>
        if r.1 then ok (some (before, x, rest)) else hashbrown_1.table.HashTable.entry.split
          Shard.add.closure.Insts.CoreOpsFunctionFnMutTupleShared5LazyEntryBool (before ++ [x]) rest r.2) = _
      refine (Straight.pass (same_exact k x) _).trans ?_
      simp [h]
    · obtain ⟨res, run, is⟩ := ih (before ++ [x])
      refine ⟨res, ?_, ?_⟩
      · change (Shard.add.closure.Insts.CoreOpsFunctionFnMutTupleShared5LazyEntryBool.call_mut k x >>= fun r =>
          if r.1 then ok (some (before, x, rest)) else hashbrown_1.table.HashTable.entry.split
            Shard.add.closure.Insts.CoreOpsFunctionFnMutTupleShared5LazyEntryBool (before ++ [x]) rest r.2) = _
        refine (Straight.pass (same_exact k x) _).trans ?_
        simpa [h] using run
      · cases res with
        | none => intro y hy; rcases List.mem_cons.mp hy with rfl | hy; exacts [h, is y hy]
        | some t => simpa using is

/-- The entry of a name, or none. -/
theorem entry_exact (t : List LazyEntry) (k : Key) : ∃ e back,
    hashbrown_1.table.HashTable.entry allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
      Shard.add.closure.Insts.CoreOpsFunctionFnMutTupleShared5LazyEntryBool Shard.add.closure_1.Insts.CoreOpsFunctionFnTupleShared3LazyEntryU64
      t k.1 k () = ok (e, back) ∧ (∀ a x b, back (.Occupied (a, x, b)) = a ++ x :: b) ∧ (∀ t, back (.Vacant t) = t) ∧
      ((∃ a x b, e = .Occupied (a, x, b) ∧ t = a ++ x :: b ∧ key x = k) ∨ (e = .Vacant t ∧ ∀ x ∈ t, key x ≠ k)) := by
  obtain ⟨res, run, is⟩ := split_exact k t []
  unfold hashbrown_1.table.HashTable.entry
  cases res with
  | none => exact ⟨_, _, Straight.pass run _, fun _ _ _ => rfl, fun _ => rfl, .inr ⟨rfl, is⟩⟩
  | some e =>
    obtain ⟨a, x, b⟩ := e
    exact ⟨_, _, Straight.pass run _, fun _ _ _ => rfl, fun _ => rfl, .inl ⟨a, x, b, rfl, is.1, is.2⟩⟩

theorem rows_few (st : Nat → Nat) (ms : List (Nat × Bool)) : (rows st ms).length ≤ ms.length := by
  induction ms using List.reverseRecOn with
  | nil => exact Nat.le_refl _
  | append_singleton ms d ih =>
    rw [NameHeads.rows_snoc, NameHeads.push, List.length_append]
    split
    · split <;> simp <;> omega
    · simp

theorem about_few (ds : List Definition) (k : Key) : (about ds k).length ≤ ds.length := by
  simp [about, List.length_filter_le]

theorem about_mem {ds : List Definition} {k : Key} {x : Nat × Bool} (h : x ∈ about ds k) : ∃ d ∈ ds, number d.member = x.1 := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  exact ⟨d, (List.mem_filter.mp hd).1, rfl⟩

theorem about_sorted {ds : List Definition} (h : ds.Pairwise fun a b => number a.member ≤ number b.member) (k : Key) :
    ((about ds k).map (·.1)).Pairwise (· ≤ ·) := by
  unfold about
  rw [List.map_map, List.pairwise_map]
  exact (h.filter _).imp fun h => h

private theorem compare_exact (a b : Key) : (Pair.Insts.CoreCmpEq core.cmp.EqU64 core.cmp.EqU32).partialEqInst.eq a b = ok (decide (a = b)) := by
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  show core.tuple.PartialEqPair.eq core.cmp.PartialEqU64 core.cmp.PartialEqU32 (a, x) (b, y) = _
  by_cases h : a = b <;> by_cases g : x = y <;> simp [core.tuple.PartialEqPair.eq, h, g]

/-- A map has each key once. -/
private theorem entry_once {K V : Type} [DecidableEq K] (eq : core.cmp.Eq K) (m : std.collections.hash.map.HashMap K V) (q : K)
    (compare : ∀ x, eq.partialEqInst.eq q x = ok (decide (q = x))) {e : std.collections.hash.map.Entry K V} {back} {v old w : V} {put}
    (run : m.entry eq q = ok (e, back)) (get : e.or_insert v = ok (old, put)) (once : (m.entries.map (·.1)).Nodup) :
    ((put w).entries.map (·.1)).Nodup := by
  obtain ⟨entries⟩ := m
  have at_ := std.collections.hash.map.place.spec eq q entries compare
  cases found : entries.findIdx? (fun e => decide (q = e.1)) with
  | none =>
    simp [std.collections.hash.map.HashMap.entry, at_, found] at run
    obtain ⟨rfl, -⟩ := run
    simp [std.collections.hash.map.Entry.or_insert] at get
    obtain ⟨-, rfl⟩ := get
    simp only [std.collections.hash.map.Entry.entries, List.map_cons, List.nodup_cons]
    refine ⟨fun c => ?_, once⟩
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp c
    have := List.findIdx?_eq_none_iff.mp found x hx
    simp [ex] at this
  | some n =>
    simp [std.collections.hash.map.HashMap.entry, at_, found] at run
    obtain ⟨rfl, -⟩ := run
    obtain ⟨lt, here, -⟩ := List.findIdx?_eq_some_iff_getElem.1 found
    simp [std.collections.hash.map.Entry.or_insert, List.getElem?_eq_getElem lt] at get
    obtain ⟨-, rfl⟩ := get
    simp only [std.collections.hash.map.Entry.entries, List.map_set]
    have : (entries.map (·.1)).set n entries[n].1 = entries.map (·.1) := by
      apply List.ext_getElem?
      intro i
      by_cases c : n = i <;> simp [List.getElem?_set, c]
      subst c; simp [lt]
    rw [this]
    exact once

/-- A provider in another archive than the first goes into the name's list. -/
theorem spread_exact {o : ScanOrder} {ms : List (Nat × Bool)} {x : LazyEntry} {md : Metadata}
    {map : std.collections.hash.map.HashMap (Std.U64 × Std.U32) (alloc.vec.Vec Provider)} {m : MemberIndex} {real : Bool}
    (n : Named o ms x.ordinal md ((map.entries.find? fun e => decide (key x = e.1)).map Prod.snd)) (r : Rowed (start o))
    (sorted : ((ms ++ [(number m, real)]).map (·.1)).Pairwise (· ≤ ·)) (inside : ∀ y ∈ ms ++ [(number m, real)], y.1 < o.start.val.length)
    (far : NameOrdinals.several x.ordinal ∨ number md.any_member < start o (number m)) (room : ms.length < Usize.max) :
    ∃ after ord next, note_provider o map x (firm md m real) m real = ok (after, { x with ordinal := ord }) ∧ label ord = label x.ordinal ∧
      Named o (ms ++ [(number m, real)]) ord (firm md m real) (some next) ∧
      (∀ k, (after.entries.find? fun e => decide (k = e.1)).map Prod.snd =
        if k = key x then some next else (map.entries.find? fun e => decide (k = e.1)).map Prod.snd) ∧
      ((map.entries.map (·.1)).Nodup → (after.entries.map (·.1)).Nodup) := by
  have firstIn : number md.any_member ∈ ms.map (·.1) := List.mem_of_mem_head? n.first
  have inside_ : ∀ y ∈ ms.map (·.1), y < o.start.val.length ∧ y ≤ number m := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rw [List.map_append, List.pairwise_append] at sorted
    exact ⟨inside z (List.mem_append_left _ hz), sorted.2.2 _ hy _ (by simp)⟩
  obtain ⟨p, firstRun, member, strong_⟩ := NameProviders.first_exact o (firm md m real) (inside_ _ firstIn).1 (by
    intro y hy
    have := n.firm m real
    rw [hy] at this
    obtain ⟨d, hd, ed⟩ := Option.map_eq_some_iff.mp this.symm
    exact ed ▸ inside d (List.mem_of_find?_eq_some hd))
  obtain ⟨start_, grow⟩ := n.spread (new := x.ordinal) (real := real) r sorted far (p := p) member strong_
  have sorted' : (ms.map (·.1)).Pairwise (· ≤ ·) := by
    rw [List.map_append, List.pairwise_append] at sorted; exact sorted.1
  obtain ⟨one, oneRun, eo⟩ : ∃ one : alloc.vec.Vec Provider,
      note_provider.closure.Insts.CoreOpsFunctionFnOnceTupleVecProvider.call_once (o, firm md m real) () = ok one ∧ one.val = [p] := by
    refine ⟨alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [p])), ?_, ?_⟩
    · unfold note_provider.closure.Insts.CoreOpsFunctionFnOnceTupleVecProvider.call_once
      refine (Straight.pass firstRun _).trans ?_
      simp [lift]
    · simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
      exact Slice.from_val _ _
  obtain ⟨e, put, entryRun, getRun, reads⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec
    (Pair.Insts.CoreCmpEq core.cmp.EqU64 core.cmp.EqU32) map (key x) one (compare_exact _)
  have with_ : std.collections.hash.map.Entry.or_insert_with note_provider.closure.Insts.CoreOpsFunctionFnOnceTupleVecProvider e (o, firm md m real) =
      e.or_insert one := by
    cases e with
    | Vacant e => exact Straight.pass oneRun _
    | Occupied e => rfl
  let list := ((map.entries.find? fun e => decide (key x = e.1)).map Prod.snd).getD one
  have shown : list.val.map view = rows (start o) ms := by
    rw [← start_]
    show (Option.getD _ one).val.map view = NameRow.base _ p
    cases h : (map.entries.find? fun e => decide (key x = e.1)).map Prod.snd with
    | none => simp [NameRow.base, eo]
    | some v => simp [NameRow.base]
  have from_ : ∀ q ∈ list.val, number q.member ∈ ms.map (·.1) ∧ ∀ s, q.strong = some s → number s ∈ ms.map (·.1) := by
    intro q hq
    have hq : view q ∈ rows (start o) ms := shown ▸ List.mem_map_of_mem hq
    refine ⟨?_, fun s hs => ?_⟩
    · have := (((NameHeads.heads_exact r _ sorted').mem (number q.member)).mp (by
        rw [← NameHeads.rows_heads]; exact List.mem_map_of_mem hq)).1
      exact this
    · have str := NameHeads.rows_strong r ms sorted' _ hq
      simp only [view, hs, Option.map_some] at str
      obtain ⟨d, hd, ed⟩ := Option.map_eq_some_iff.mp str.symm
      exact ed ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hd)
  obtain ⟨dup, next, insertRun, pushed, dup_⟩ := NameProviders.insert_exact o list m real (inside (number m, real) (by simp))
    (fun q hq => (inside_ _ (from_ q hq).1).1)
    (fun q hq => ⟨(inside_ _ (from_ q (List.mem_of_getLast? hq)).1).2, fun s hs => (inside_ _ ((from_ q (List.mem_of_getLast? hq)).2 s hs)).2⟩)
    (by
      have : list.val.length = (rows (start o) ms).length := by rw [← shown]; simp
      have := rows_few (start o) ms
      omega)
  obtain ⟨ord, flagRun, sameLabel, several_, twice_⟩ := NameOrdinals.flags_exact x.ordinal (decide (alloc.vec.Vec.len next > 1#usize)) dup
  obtain ⟨-, grow⟩ := n.spread (new := ord) (real := real) r sorted far (p := p) member strong_
  refine ⟨⟨(put next).entries⟩, ord, next, ?_, sameLabel, ?_, fun k => reads next k, entry_once _ map _ (compare_exact _) entryRun getRun⟩
  · unfold note_provider
    refine (Straight.pass entryRun _).trans ((Straight.pass (with_.trans getRun) _).trans ((Straight.pass insertRun _).trans ?_))
    exact (Straight.pass flagRun _).trans rfl
  · refine grow dup next (by rw [pushed, shown, start_]) (by rw [dup_, shown, start_]) ?_ twice_
    rw [several_, decide_eq_true_iff]
    exact Iff.rfl

private theorem mid {α : Type} (a b : List α) (x y : α) (n : Nat) : (a ++ y :: b)[n]? = if n = a.length then some y else (a ++ x :: b)[n]? := by
  rw [List.getElem?_append, List.getElem?_append]
  by_cases h : n = a.length
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with lt | gt
    · simp [lt, h]
    · have : ¬ n < a.length := by omega
      obtain ⟨k, hk⟩ : ∃ k, n - a.length = k + 1 := ⟨n - a.length - 1, by omega⟩
      simp [this, h, hk]

/-- Two entries have two names. -/
theorem Filled.apart {o : ScanOrder} {ds : List Definition} {s : Shard} {slots : List (Option Metadata)} (f : Filled o ds s slots)
    {i n : Nat} {x e : LazyEntry} (hi : s.names[i]? = some x) (hn : s.names[n]? = some e) (ne : n ≠ i) : key e ≠ key x := by
  intro c
  have n1 : (s.names.map key)[n]? = some (key x) := by simp [hn, c]
  have n2 : (s.names.map key)[i]? = some (key x) := by simp [hi]
  exact ne ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp n1).1 f.once).mp (n1.trans n2.symm))

/-- Add one more definition to the entry of its name. -/
theorem Filled.change {o : ScanOrder} {ds : List Definition} {s t : Shard} {slots after : List (Option Metadata)} {d : Definition}
    (f : Filled o ds s slots) {a b : List LazyEntry} {x : LazyEntry} (names : s.names = a ++ x :: b) (is : key x = named d)
    {ord : NameOrdinal} {md : Metadata} (names' : t.names = a ++ { x with ordinal := ord } :: b) (same : label ord = label x.ordinal)
    (start_ : t.start = s.start) (used : t.used = s.used) (slot : after = slots.set a.length (some md)) (inside : a.length < slots.length)
    (lists : (t.providers.entries.map (·.1)).Nodup)
    (new : Named o (about ds (named d) ++ [(number d.member, d.real)]) ord md (row t (named d)))
    (others : ∀ k, k ≠ named d → row t k = row s k) : Filled o (ds ++ [d]) t after := by
  have keys : t.names.map key = s.names.map key := by rw [names, names']; simp [key]
  have here : s.names[a.length]? = some x := by rw [names]; simp
  refine ⟨by rw [keys]; exact f.once, ?_, lists, ?_, fun k => ?_, fun k hk => ?_, fun n e he => ?_⟩
  · rw [used, f.used, names, names']; simp
  · have := f.few; rw [List.length_append]; rw [names] at this; rw [names']; simp at this ⊢; omega
  · rw [keys, f.known]
    constructor
    · rintro ⟨y, hy, e⟩; exact ⟨y, by simp [hy], e⟩
    · rintro ⟨y, hy, e⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact ⟨y, hy, e⟩
      · simp only [List.mem_singleton] at hy
        subst hy
        exact (f.known k).mp (by rw [names, ← e, ← is]; simp)
  · rw [keys] at hk
    rw [others k (fun c => hk (by rw [names, c, ← is]; simp))]
    exact f.bare k hk
  · rw [names', mid a b x, ← names] at he
    rw [slot, List.getElem?_set]
    by_cases h : n = a.length
    · rw [ite_eq_left h] at he
      cases he
      have old := (f.at_ _ _ here).1
      refine ⟨by rw [start_, h]; exact same.trans old, md, by simp [h, inside], ?_⟩
      have ek : key { x with ordinal := ord } = named d := is
      rw [ek, about_snoc, ite_eq_left rfl]
      exact new
    · rw [ite_eq_right h] at he
      obtain ⟨lab, md', at_, was⟩ := f.at_ n e he
      have ne := is ▸ f.apart here he h
      refine ⟨by rw [start_]; exact lab, md', by simp [Ne.symm h, at_], ?_⟩
      rw [about_snoc, ite_eq_right (Ne.symm ne), others _ ne]
      exact was

theorem add_exact {o : ScanOrder} {ds : List Definition} {s : Shard} {slots : Slice (Option Metadata)} {d : Definition}
    (f : Filled o ds s slots.val) (l : Later ds s) (r : Rowed (start o)) (sorted : (ds ++ [d]).Pairwise fun a b => number a.member ≤ number b.member)
    (inside : ∀ x ∈ ds ++ [d], number x.member < o.start.val.length) (archive : d.archive.val = start o (number d.member))
    (space : ds.length < slots.val.length) (room : (s.start.val + slots.val.length) * 4 ≤ Usize.max) :
    ∃ t after, s.add o slots d = ok (t, after) ∧ Filled o (ds ++ [d]) t after.val ∧ Later (ds ++ [d]) t ∧ t.start = s.start ∧
      after.val.length = slots.val.length ∧ t.versioned = s.versioned := by
  have sortedK := about_sorted sorted (named d)
  rw [about_snoc, ite_eq_left rfl] at sortedK
  have insideK : ∀ y ∈ about ds (named d) ++ [(number d.member, d.real)], y.1 < o.start.val.length := by
    intro y hy
    have : y ∈ about (ds ++ [d]) (named d) := by rw [about_snoc, ite_eq_left rfl]; exact hy
    obtain ⟨x, hx, e⟩ := about_mem this
    exact e ▸ inside x hx
  have fewK : (about ds (named d)).length < Usize.max := by
    have := about_few ds (named d)
    have : slots.val.length ≤ Usize.max := slots.property
    omega
  obtain ⟨e, back, entryRun, back1, back2, cases_⟩ := entry_exact s.names (named d)
  unfold Shard.add
  rcases cases_ with ⟨a, x, b, rfl, names, is⟩ | ⟨rfl, none_⟩
  · have here : s.names[a.length]? = some x := by rw [names]; simp
    obtain ⟨lab, md, slot, n⟩ := f.at_ _ _ here
    rw [is] at n
    have at_ : a.length < slots.val.length := (List.getElem?_eq_some_iff.mp slot).1
    obtain ⟨i, iRun, ei⟩ := NameOrdinals.index_exact x.ordinal (by omega)
    obtain ⟨i1, sub, wrap, e1⟩ := Straight.minusSize i s.start (by omega)
    have e1 : i1.val = a.length := by omega
    obtain ⟨⟨q, put⟩, get, eq_, eput⟩ := Straight.result (Slice.index_mut_usize_spec slots i1 (by show i1.val < slots.val.length; omega))
    have eq_ : q = some md := by
      have : slots.val[i1.val]? = some (some md) := by rw [e1]; exact slot
      obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp this
      exact eq_.trans h
    have eput : put = slots.set i1 := eput
    subst eq_ eput
    have other := NameProviders.other_exact md.any_member d.member
    obtain ⟨k, kRun, ek₀⟩ := NameOrdinals.key_exact x.ordinal
    obtain ⟨mi, mRun, em⟩ := NameProviders.index_exact d.member
    obtain ⟨ld, ldRun, ld_⟩ : ∃ ld, (if decide (number md.any_member ≠ number d.member) = true then (do
        let i2 ← x.ordinal.key
        let i3 ← d.member.index
        LaterDefiners.note s.later i2 i3) else ok s.later) = ok ld ∧ ∀ v', ld.list = some v' → ∃ v, s.later.list = some v ∧
          v'.val = v.val ++ if number md.any_member ≠ number d.member then [(k, mi)] else [] := by
      by_cases h : number md.any_member = number d.member
      · exact ⟨s.later, by simp [h], fun v' e => ⟨v', e, by simp [h]⟩⟩
      · obtain ⟨ld, run, -, is⟩ := note_exact s.later k mi
        refine ⟨ld, ?_, fun v' e => ?_⟩
        · rw [ite_eq_left (by simpa using h)]
          exact (Straight.pass kRun _).trans ((Straight.pass mRun _).trans run)
        · obtain ⟨v, e1, e2⟩ := is v' e; exact ⟨v, e1, by simp [h, e2]⟩
    have later (t : Shard) (ord : NameOrdinal) (names' : t.names = a ++ { x with ordinal := ord } :: b) (same : label ord = label x.ordinal)
        (start_ : t.start = s.start) (is' : t.later = ld) : Later (ds ++ [d]) t := by
      intro v' hv
      obtain ⟨v, hv, ev⟩ := ld_ v' (is' ▸ hv)
      obtain ⟨low, rows_⟩ := l v hv
      have size : t.names.length = s.names.length := by rw [names, names']; simp
      refine ⟨fun p hp => ?_, fun j e he => ?_⟩
      · rw [start_, size]
        rw [ev] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact low p hp
        · split at hp
          · simp only [List.mem_singleton] at hp
            subst hp
            show k.val ≤ _
            rw [names]; simp; omega
          · cases hp
      · rw [names', mid a b x, ← names] at he
        rw [ev, List.filter_append, List.map_append]
        by_cases h : j = a.length
        · rw [ite_eq_left h] at he
          cases he
          have old := rows_ _ _ here
          have ek : key { x with ordinal := ord } = named d := is
          rw [is] at old
          rw [ek, about_snoc, ite_eq_left rfl, List.map_append, List.filter_append, List.head?_append, n.first]
          rw [n.first] at old
          show List.map _ (List.filter (fun p : Std.Usize × Std.Usize => decide (p.1.val = label ord)) _) ++ _ = _
          rw [same, old]
          by_cases ne : number md.any_member = number d.member <;> simp [ne, ek₀, em]
        · rw [ite_eq_right h] at he
          have ne := is ▸ f.apart here he h
          rw [about_snoc, ite_eq_right (Ne.symm ne), rows_ j e he]
          have off : ¬ k.val = label e.ordinal := by have := (f.at_ j e he).1; omega
          split <;> simp [off]
    have firm_ : (if d.real then if core.option.Option.is_none md.real_member then ok (some d.member) else ok md.real_member else ok md.real_member) =
        ok (firm md d.member d.real).real_member := by
      cases d.real <;> cases h : md.real_member <;> simp [firm, h]
    obtain ⟨many, manyRun, many_⟩ := NameOrdinals.multi_exact x.ordinal
    obtain ⟨fi, fRun, ef⟩ := NameProviders.index_exact md.any_member
    have n' : Named o (about ds (named d)) x.ordinal md ((s.providers.entries.find? fun e => decide (key x = e.1)).map Prod.snd) := by
      rw [is]; exact n
    -- The way to the test for a second archive.
    have way {rest : Bool → Result (Shard × Slice (Option Metadata))} {res : Result (Shard × Slice (Option Metadata))} (h : rest many = res) :
        (x.ordinal.multi >>= rest) = res := (Straight.pass manyRun _).trans h
    by_cases far : NameOrdinals.several x.ordinal ∨ number md.any_member < start o (number d.member)
    · obtain ⟨map, ord, next, spreadRun, same, new, reads, lists⟩ := NameShard.spread_exact n' r sortedK insideK far fewK
      let t : Shard := { s with names := back (.Occupied (a, { x with ordinal := ord }, b)), providers := map, later := ld }
      refine ⟨t, slots.set i1 (some (firm md d.member d.real)), ?_, ?_, ?_, rfl, by rw [Slice.set_val_eq, List.length_set], rfl⟩
      · refine (Straight.pass entryRun _).trans ?_
        refine (Straight.pass (x := (x, (fun y => (a, y, b)), fun e => e)) rfl _).trans ?_
        refine (Straight.pass iRun _).trans ?_
        refine (Straight.pass (x := i1) (by first | exact sub | exact congrArg ok wrap) _).trans ?_
        refine (Straight.pass get _).trans ?_
        refine (Straight.pass other _).trans ?_
        refine (Straight.pass ldRun _).trans ?_
        refine (Straight.pass firm_ _).trans ?_
        refine way ?_
        by_cases m : many = true
        · rw [ite_eq_left m]
          exact (Straight.pass spreadRun _).trans rfl
        · rw [ite_eq_right m]
          refine (Straight.pass fRun _).trans ?_
          have : fi < d.archive := by
            show fi.val < d.archive.val
            rw [ef, archive]; exact far.resolve_left fun c => m (many_.mpr c)
          rw [ite_eq_left this]
          exact (Straight.pass spreadRun _).trans rfl
      · refine f.change names is (t := t) (ord := ord) (md := firm md d.member d.real) (back1 _ _ _) same rfl rfl (by simp [e1]) at_ (lists f.lists) ?_ ?_
        · show Named o _ ord _ ((map.entries.find? fun e => decide (named d = e.1)).map Prod.snd)
          rw [reads, ite_eq_left is.symm]; exact new
        · intro k hk
          show (map.entries.find? fun e => decide (k = e.1)).map Prod.snd = _
          rw [reads, ite_eq_right (is ▸ hk)]; rfl
      · exact later t ord (back1 _ _ _) same rfl rfl
    · obtain ⟨one, near⟩ := not_or.mp far
      obtain ⟨ord, flagRun, same, several_, twice_⟩ := NameOrdinals.flags_exact x.ordinal false (decide (number md.any_member ≠ number d.member))
      let t : Shard := { s with names := back (.Occupied (a, { x with ordinal := ord }, b)), later := ld }
      refine ⟨t, slots.set i1 (some (firm md d.member d.real)), ?_, ?_, ?_, rfl, by rw [Slice.set_val_eq, List.length_set], rfl⟩
      · refine (Straight.pass entryRun _).trans ?_
        refine (Straight.pass (x := (x, (fun y => (a, y, b)), fun e => e)) rfl _).trans ?_
        refine (Straight.pass iRun _).trans ?_
        refine (Straight.pass (x := i1) (by first | exact sub | exact congrArg ok wrap) _).trans ?_
        refine (Straight.pass get _).trans ?_
        refine (Straight.pass other _).trans ?_
        refine (Straight.pass ldRun _).trans ?_
        refine (Straight.pass firm_ _).trans ?_
        refine way ?_
        rw [ite_eq_right fun c => one (many_.mp c)]
        refine (Straight.pass fRun _).trans ?_
        have : ¬ fi < d.archive := by
          show ¬ fi.val < d.archive.val
          rw [ef, archive]; exact near
        rw [ite_eq_right this]
        exact (Straight.pass flagRun _).trans rfl
      · refine f.change names is (t := t) (ord := ord) (md := firm md d.member d.real) (back1 _ _ _) same rfl rfl (by simp [e1]) at_ f.lists ?_ (fun _ _ => rfl)
        exact n.stay r sortedK one (Nat.not_lt.mp near) (several_.trans (by simp)) (twice_.trans (by simp))
      · exact later t ord (back1 _ _ _) same rfl rfl
  · have unknown : named d ∉ s.names.map key := fun c => by
      obtain ⟨x, hx, e⟩ := List.mem_map.mp c
      exact none_ x hx e
    have before : about ds (named d) = [] := by
      unfold about
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro x hx
      simpa using fun c => unknown ((f.known _).mpr ⟨x, hx, c⟩)
    have usedLt : s.used.val < slots.val.length := by have := f.used; have := f.few; omega
    obtain ⟨u, plus, pwrap, eu⟩ := Straight.plusSize s.start s.used (by omega)
    obtain ⟨ord, newRun, lab, one, single⟩ := NameOrdinals.new_exact u (by omega)
    obtain ⟨v, step, swrap, ev⟩ := Straight.plusSize s.used 1#usize (by
      have : slots.val.length ≤ Usize.max := slots.property
      show _ + 1 ≤ _; omega)
    have ev : v.val = s.used.val + 1 := ev
    let first : Metadata := ⟨d.member, if d.real then some d.member else none⟩
    obtain ⟨after, write, ew⟩ := Straight.result (Slice.update_spec slots s.used (some first) usedLt)
    let x : LazyEntry := { confirm := d.confirm, ordinal := ord, name_len := d.name_len }
    have freshRun : LazyEntry.fresh d.confirm d.name_len s.start s.used = ok (x, v) := by
      unfold LazyEntry.fresh
      refine (Straight.pass (x := u) (by first | exact plus | exact congrArg ok pwrap) _).trans ?_
      refine (Straight.pass newRun _).trans ?_
      refine (Straight.pass (x := ord) rfl _).trans ?_
      first | exact (Straight.pass step _).trans rfl | exact (Straight.pass (congrArg ok swrap) _).trans rfl
    obtain ⟨into, insertRun, ei⟩ : ∃ into, hashbrown_1.table.VacantEntry.insert
        allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator s.names x = ok ((s.names, x, []), into) ∧
          into (s.names, x, []) = s.names ++ [x] := ⟨_, rfl, rfl⟩
    let t : Shard := { s with names := back (.Vacant (s.names ++ [x])), used := v }
    have names' : t.names = s.names ++ [x] := back2 _
    refine ⟨t, after, ?_, ?_, ?_, rfl, by rw [ew]; simp, rfl⟩
    · refine (Straight.pass entryRun _).trans ?_
      refine (Straight.pass (x := if d.real then some d.member else none) (by cases d.real <;> rfl) _).trans ?_
      refine (Straight.pass write _).trans ?_
      refine (Straight.pass freshRun _).trans ?_
      refine (Straight.pass insertRun _).trans ?_
      show ok (({ s with names := back (.Vacant (into (s.names, x, []))), used := v } : Shard), after) = _
      rw [ei]
    · have sole : Named o (about (ds ++ [d]) (named d)) ord first (row t (named d)) := by
        rw [about_snoc, ite_eq_left rfl, before]
        show Named o _ ord first (row s (named d))
        rw [f.bare _ unknown]
        exact NameRow.fresh o d.member d.real one single
      refine ⟨?_, ?_, f.lists, ?_, fun k => ?_, fun k hk => ?_, fun n e he => ?_⟩
      · rw [names', List.map_append, List.nodup_append]
        exact ⟨f.once, by simp, fun a ha b hb c => by simp at hb; exact unknown (by rw [show named d = a from hb.symm.trans c.symm]; exact ha)⟩
      · rw [names']; show v.val = _; have := f.used; simp; omega
      · rw [names']; have := f.few; simp; omega
      · rw [names', List.map_append, List.mem_append, f.known]
        constructor
        · rintro (⟨y, hy, e⟩ | h)
          · exact ⟨y, by simp [hy], e⟩
          · exact ⟨d, by simp, (List.mem_singleton.mp h).symm⟩
        · rintro ⟨y, hy, e⟩
          rcases List.mem_append.mp hy with hy | hy
          · exact .inl ⟨y, hy, e⟩
          · simp only [List.mem_singleton] at hy
            subst hy; exact .inr (by simp [← e]; rfl)
      · exact f.bare k fun c => hk (by rw [names', List.map_append]; exact List.mem_append_left _ c)
      · rw [names', List.getElem?_append] at he
        rw [ew, Slice.set_val_eq, List.getElem?_set, f.used]
        by_cases h : n < s.names.length
        · rw [ite_eq_left h] at he
          obtain ⟨lab', md, at_, was⟩ := f.at_ n e he
          have ne : key e ≠ named d := none_ e (List.mem_of_getElem? he)
          refine ⟨lab', md, by simp [Nat.ne_of_gt h, at_], ?_⟩
          rw [about_snoc, ite_eq_right (Ne.symm ne)]
          exact was
        · rw [ite_eq_right h] at he
          have hn : n = s.names.length := by
            have := (List.getElem?_eq_some_iff.mp he).1
            simp at this; omega
          subst hn
          simp at he
          subst he
          have := f.used
          exact ⟨by show label ord = _; rw [lab]; show _ = s.start.val + _ + 1; omega, first, by simp; omega, sole⟩
    · intro v' hv
      obtain ⟨low, rows_⟩ := l v' hv
      refine ⟨fun p hp => ?_, fun n e he => ?_⟩
      · have := low p hp; rw [names']; show _ ≤ s.start.val + _; simp; omega
      · rw [names', List.getElem?_append] at he
        by_cases h : n < s.names.length
        · rw [ite_eq_left h] at he
          have ne : key e ≠ named d := none_ e (List.mem_of_getElem? he)
          rw [about_snoc, ite_eq_right (Ne.symm ne)]
          exact rows_ n e he
        · rw [ite_eq_right h] at he
          have hn : n = s.names.length := by
            have := (List.getElem?_eq_some_iff.mp he).1
            simp at this; omega
          subst hn
          simp at he
          subst he
          have ek : key x = named d := rfl
          rw [ek, about_snoc, ite_eq_left rfl, before, List.map_eq_nil_iff.mpr]
          · simp
          · rw [List.filter_eq_nil_iff]
            intro p hp
            have := low p hp
            have := f.used
            have : ¬ p.1.val = label ord := by omega
            simpa using this

/-- All the definitions, one after another. -/
def whole (o : ScanOrder) : List Definition → Shard × Slice (Option Metadata) → Result (Shard × Slice (Option Metadata))
  | [], x => ok x
  | d :: ds, x => do let next ← x.1.add o x.2 d; whole o ds next

private theorem whole_from {o : ScanOrder} (r : Rowed (start o)) (ds : List Definition) : ∀ {done : List Definition} {s : Shard} {slots : Slice (Option Metadata)},
    Filled o done s slots.val → Later done s → ((done ++ ds).Pairwise fun a b => number a.member ≤ number b.member) →
    (∀ x ∈ done ++ ds, number x.member < o.start.val.length ∧ x.archive.val = start o (number x.member)) →
    (done ++ ds).length ≤ slots.val.length → (s.start.val + slots.val.length) * 4 ≤ Usize.max →
    ∃ t after, whole o ds (s, slots) = ok (t, after) ∧ Filled o (done ++ ds) t after.val ∧ Later (done ++ ds) t ∧ t.start = s.start := by
  induction ds with
  | nil => intro done s slots f l _ _ _ _; exact ⟨s, slots, rfl, by simpa using f, by simpa using l, rfl⟩
  | cons d ds ih =>
    intro done s slots f l sorted inside space room
    have split : done ++ d :: ds = (done ++ [d]) ++ ds := by simp
    rw [split] at sorted inside space
    obtain ⟨t, after, run, f', l', start_, size, -⟩ := add_exact f l r (List.pairwise_append.mp sorted).1
      (fun x hx => (inside x (List.mem_append_left _ hx)).1) (inside d (by simp)).2 (by simp at space; omega) room
    obtain ⟨u, last, run', f'', l'', start'⟩ := ih f' l' sorted inside (by rw [size]; exact space) (by rw [size, start_]; exact room)
    exact ⟨u, last, (Straight.pass run _).trans run', split ▸ f'', split ▸ l'', start'.trans start_⟩

/-- A new shard, and all the definitions of its names in the order of their members. -/
theorem whole_exact {o : ScanOrder} (r : Rowed (start o)) (ds : List Definition) (reserve from_ limit : Std.Usize) (slots : Slice (Option Metadata))
    (sorted : ds.Pairwise fun a b => number a.member ≤ number b.member)
    (inside : ∀ x ∈ ds, number x.member < o.start.val.length ∧ x.archive.val = start o (number x.member))
    (space : ds.length ≤ slots.val.length) (room : (from_.val + slots.val.length) * 4 ≤ Usize.max) :
    ∃ s t after, Shard.new reserve from_ limit = ok s ∧ whole o ds (s, slots) = ok (t, after) ∧ Filled o ds t after.val ∧ Later ds t ∧
      t.start = from_ := by
  let s : Shard := ⟨[], ⟨[]⟩, ⟨some (alloc.vec.Vec.new _), limit⟩, alloc.vec.Vec.new _, from_, 0#usize⟩
  have f : Filled o [] s slots.val := ⟨List.nodup_nil, rfl, List.nodup_nil, Nat.le_refl _, by simp [s], fun _ _ => rfl, by simp [s]⟩
  have l : Later [] s := by
    intro v hv
    cases hv
    exact ⟨by simp, by simp [s]⟩
  have newRun : Shard.new reserve from_ limit = ok s := by
    simp [Shard.new, s, hashbrown_1.table.HashTableTGlobal.with_capacity, std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default]
  obtain ⟨t, after, run, f', l', start_⟩ := whole_from r ds f l sorted inside space room
  exact ⟨s, t, after, newRun, run, f', l', start_⟩

#print axioms note_exact
#print axioms add_exact
#print axioms whole_exact
end NameShard
