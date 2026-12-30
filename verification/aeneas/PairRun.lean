import PairCalm

/-! The scan of the link in `PairWitness` runs, in two rounds. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_lazy_table bald_resolve_extract_pipeline.bald_resolve_lazy_providers
open LinkResolve (Object Defn Demand Served Offers Provides Shelf Place Lazy demands)
namespace PairWitness
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open DrainRun DrainStep ScanReplay AppendRows
open ProviderPick (number several label)
open ScanWitness (vec mem nameRef spelt Visit Waiting Chosen unroll_loop)

abbrev Provided := std.collections.hash.map.HashMap Std.Usize (Std.Usize × bald_resolve_extract_chosen.Claim)

variable {g g' : Tracking}

/-- The choices with these providers and visits. The run changes nothing else. -/
def state (g : Tracking) (p : Provided) (vs : alloc.vec.Vec Visit) (v : Visit) : Chosen := { (chosen g) with providers := p, order := .Scan vs, visit := v }

theorem chosen_state : (chosen g) = state g ⟨[]⟩ (vec [⟨5#u32, 0#u32, 0#u32⟩, ⟨5#u32, 0#u32, 1#u32⟩, ⟨5#u32, 0#u32, 2#u32⟩, ⟨5#u32, 0#u32, 2#u32⟩, ⟨5#u32, 0#u32, 4#u32⟩]) ⟨0#u32, 0#u32, 0#u32⟩ := rfl

/-- The reference of input 1. -/
def next : SeedNeeds.Entry := ⟨two, some (mem 4#u32), mem 4#u32, false, false, false, false, false, false, false, false⟩

/-- The scan with these names of the visit. -/
def scanned (w : Waiting) (v : Visit) (d : ServeScan.Names) : ScanWitness.Scan := ⟨w, (), none, v, d⟩

theorem targets : ask.target = ok 1#usize ∧ next.target = ok 3#usize := by
  constructor
  · obtain ⟨i, index, ei⟩ := ProviderPick.index_exact (mem 2#u32)
    have : i = 1#usize := UScalar.eq_of_val_eq ei
    subst this
    unfold bald_resolve_extract_queue.QueueEntry.target
    simpa [lift, ask, core.option.Option.unwrap_or] using index
  · obtain ⟨i, index, ei⟩ := ProviderPick.index_exact (mem 4#u32)
    have : i = 3#usize := UScalar.eq_of_val_eq ei
    subst this
    unfold bald_resolve_extract_queue.QueueEntry.target
    simpa [lift, next, core.option.Option.unwrap_or] using index

/-- `has_turn` lets a reference go on to its member, in a visit after the one before. -/
theorem takes_turn (t : LazyTable) (order_ : t.order = order) (p : Provided) (vs : alloc.vec.Vec Visit) (v0 v old : Visit) (d : List Std.Usize) (w : Waiting) (qs : Slice SeedNeeds.Entry) (cs : Slice (Slice Std.U8 × bald_resolve_extract_types.WhyReferrer))
    (fl : Slice Bool) (i target : Std.Usize) (e : SeedNeeds.Entry) (here : qs.val[i.val]? = some e) (plain : e.upgrade_common = false) (dup : e.entry.dup = ok false)
    (target_ : e.target = ok target) (off : fl.val[target.val]? = some false)
    (fresh : core.cmp.PartialEq.ne.trait_default bald_resolve_extract_pipeline.bald_resolve_scan_order.Visit.Insts.CoreCmpPartialEqVisit old v = ok true)
    (allow : bald_resolve_group_passes.tracking.GroupTracking.allows g v = ok (true, g')) :
    bald_resolve_extract_drain.has_turn members t (state g p vs v0) () (qs, cs, fl) nothing (scanned w old (.Sparse ⟨d⟩)) (v, 0#u32, i) =
      ok (true, state g' p vs v, qs, scanned w v (.Sparse ⟨[]⟩)) := by
  obtain ⟨k, packs, -⟩ := ScanQueue.sweep_exact v 0#u32
  have over : bald_resolve_extract_drain.pass_over t (state g p vs v0) () k = ok (state g p vs v0, ()) := by
    unfold bald_resolve_extract_drain.pass_over
    refine (Straight.pass (x := ((chosen g).map_walk, (chosen g).group_passes, ())) ?_ _).trans rfl
    unfold bald_resolve_extract_drain.pass_over_loop
    rw [unroll_loop]
    refine (Straight.pass (x := ControlFlow.done ((chosen g).map_walk, (chosen g).group_passes, ())) ?_ _).trans rfl
    unfold bald_resolve_extract_drain.pass_over_loop.body
    exact (Straight.pass (x := none) rfl _).trans rfl
  have no : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_resolve_extract_queue.ReadDefinition) nothing 0#usize = ok none := by
    simp [core.slice.Slice.get, nothing]
  have walks : bald_resolve_map_walk.MapWalk.advance members (chosen g).map_walk t () (v, 0#u32, target) nothing = ok (chosen g).map_walk := by
    unfold bald_resolve_map_walk.MapWalk.advance
    refine (Straight.pass (x := t.order) rfl _).trans ?_
    rw [order_]
    refine (Straight.pass (x := false) rfl _).trans ?_
    refine (Straight.pass (x := ((chosen g).map_walk.commons, true)) ?_ _).trans ?_
    · exact (Straight.pass (x := true) rfl _).trans ((Straight.pass (x := true) rfl _).trans rfl)
    refine (Straight.pass (x := false) rfl _).trans ?_
    refine (Straight.pass (x := ()) ?_ _).trans ?_
    · exact (Straight.pass (x := false) rfl _).trans rfl
    refine (Straight.pass (x := 0#usize) ?_ _).trans rfl
    unfold bald_resolve_map_walk.MapWalk.advance_loop0
    rw [unroll_loop]
    refine (Straight.pass (x := ControlFlow.done 0#usize) ?_ _).trans rfl
    unfold bald_resolve_map_walk.MapWalk.advance_loop0.body
    exact (Straight.pass no _).trans rfl
  obtain ⟨key, keyed, -⟩ := ProviderPick.key_exact e.entry
  have item : Slice.index_usize qs i = ok e := by simp [Slice.index_usize, here]
  have loaded : Slice.index_usize fl target = ok false := by simp [Slice.index_usize, off]
  unfold bald_resolve_extract_drain.has_turn
  refine (Straight.pass packs _).trans ?_
  refine (Straight.pass over _).trans ?_
  refine (Straight.pass (x := (false, (chosen g).map_walk)) rfl _).trans ?_
  refine (Straight.pass (x := (true, g')) allow _).trans ?_
  refine (Straight.pass item _).trans ?_
  refine (Straight.pass (x := target) target_ _).trans ?_
  refine (Straight.pass loaded _).trans ?_
  refine (Straight.pass walks _).trans ?_
  obtain ⟨c, cause⟩ : ∃ c, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice ((Slice Std.U8) × bald_resolve_extract_types.WhyReferrer)) cs i = ok c :=
    ⟨_, by simp only [core.slice.Slice.get]; rfl⟩
  refine (Straight.pass cause _).trans ?_
  refine (Straight.pass (x := c.map (·.1)) (by cases c <;> [rfl; exact (Straight.pass rfl _).trans rfl]) _).trans ?_
  refine (Straight.pass (x := (true, (chosen g).map_walk)) rfl _).trans ?_
  refine (ite_eq_left rfl).trans ?_
  refine (Straight.pass (x := true) fresh _).trans ?_
  refine (Straight.pass (x := (v, (.Sparse ⟨[]⟩ : ServeScan.Names))) ?_ _).trans ?_
  · refine (Straight.pass (x := (.Sparse ⟨[]⟩ : ServeScan.Names)) ?_ _).trans rfl
    exact (Straight.pass (x := (⟨[]⟩ : std.collections.hash.set.HashSet Std.Usize)) rfl _).trans rfl
  refine (Straight.pass (x := t.order) rfl _).trans ?_
  refine (Straight.pass keyed _).trans ?_
  rw [plain]
  refine (Straight.pass (x := false) rfl _).trans ?_
  refine (Straight.pass (x := true) ?_ _).trans rfl
  refine (Straight.pass dup _).trans ?_
  exact (Straight.pass (x := false) rfl _).trans rfl

/-- The provider of a name. -/
def held_by (p : Provided) (k : Std.Usize) : Option (Std.Usize × bald_resolve_extract_chosen.Claim) := (p.entries.find? fun e => decide (k = e.1)).map Prod.snd

theorem provide (p : Provided) (k : Std.Usize) (y : Std.Usize × bald_resolve_extract_chosen.Claim) :
    ∃ e put, p.entry core.cmp.EqUsize k = ok (e, fun e => ⟨e.entries⟩) ∧ e.or_insert y = ok ((held_by p k).getD y, put) ∧ ∀ w, held_by ⟨(put w).entries⟩ k = some w := by
  obtain ⟨e, put, h1, h2, h3⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec core.cmp.EqUsize p k y (fun _ => rfl)
  exact ⟨e, put, h1, h2, fun w => (h3 w k).trans (ite_eq_left rfl)⟩

/-- Input 1 becomes the provider of its name. Name 2 is in one archive. -/
theorem admitted (t : LazyTable) (vs : alloc.vec.Vec Visit) (v : Visit) :
    (∃ p, bald_resolve_extract_chosen.Chosen.admits (state g ⟨[]⟩ vs v) t ask 1#usize = ok (true, state g p vs v) ∧ held_by p 1#usize = some (1#usize, .Picked)) ∧
      ∀ p, bald_resolve_extract_chosen.Chosen.admits (state g p vs v) t next 3#usize = ok (true, state g p vs v) := by
  constructor
  · obtain ⟨e, put, h1, h2, h3⟩ := provide ⟨[]⟩ 1#usize (1#usize, .Picked)
    refine ⟨⟨(put (1#usize, .Picked)).entries⟩, ?_, h3 _⟩
    unfold bald_resolve_extract_chosen.Chosen.admits
    refine (Straight.pass (x := t.order) rfl _).trans ?_
    refine (Straight.pass names_.1.2.2.1 _).trans ?_
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass names_.1.2.1 _).trans ?_
    refine (Straight.pass names_.1.2.2.2 _).trans ?_
    refine (Straight.pass h1 _).trans ?_
    refine (Straight.pass h2 _).trans ?_
    rfl
  · intro p
    unfold bald_resolve_extract_chosen.Chosen.admits
    refine (Straight.pass (x := t.order) rfl _).trans ?_
    refine (Straight.pass names_.2.2.2.1 _).trans ?_
    refine (Straight.pass rfl _).trans ?_
    exact (Straight.pass names_.2.2.1 _).trans rfl

theorem picked : bald_resolve_extract_chosen.Claim.Insts.CoreCmpPartialEqClaim.eq .Picked .Picked = ok true := by
  unfold bald_resolve_extract_chosen.Claim.Insts.CoreCmpPartialEqClaim.eq
  simp [Discriminant.read_discriminant, bald_resolve_extract_chosen.Claim.read_discriminant]

/-- What a loaded member writes down for its definition: something only for a name of several archives. -/
theorem recorded (t : LazyTable) (start : Std.Usize) (vs : alloc.vec.Vec Visit) (v : Visit) (p : Provided) (e : EntryRef) (i : Std.Usize)
    (known : (e = one ∧ i = 1#usize ∧ held_by p 1#usize = some (1#usize, .Picked)) ∨ e = two) :
    ∃ p' d' several, e.multi = ok several ∧
      ((if several then (ServeScan.writer (σ := Unit)).record ⟨t.order, i, start, .Lld⟩ (state g p vs v) (.Sparse ⟨[]⟩) e .Real
        else do
          let twice ← e.dup
          if twice then (ServeScan.writer (σ := Unit)).record ⟨t.order, i, start, .Lld⟩ (state g p vs v) (.Sparse ⟨[]⟩) e .Real else ok (state g p vs v, (.Sparse ⟨[]⟩ : ServeScan.Names))) =
        ok (state g p' vs v, .Sparse ⟨d'⟩)) := by
  rcases known with ⟨rfl, rfl, mine⟩ | rfl
  · obtain ⟨f, back, h1, h2, h3⟩ := provide p 1#usize (1#usize, .Lld)
    rw [mine] at h2
    refine ⟨⟨(back (1#usize, .Picked)).entries⟩, [1#usize], true, names_.1.2.1, ?_⟩
    · refine (ite_eq_left rfl).trans ?_
      show bald_resolve_extract_drain.OrderedRecord.Insts.Bald_resolve_extract_symbolsRecord0ChosenDefinitionSet.record _ _ _ _ _ = _
      have put : bald_resolve_lazy_buffers.seen.DefinitionSet.insert (.Sparse ⟨[]⟩) 1#usize = ok (true, .Sparse ⟨[1#usize]⟩) := by
        unfold bald_resolve_lazy_buffers.seen.DefinitionSet.insert
        exact (Straight.pass (x := (true, (⟨[1#usize]⟩ : std.collections.hash.set.HashSet Std.Usize))) ((Straight.pass (x := false) (by simp [std.collections.hash.set.search]) _).trans rfl) _).trans rfl
      unfold bald_resolve_extract_drain.OrderedRecord.Insts.Bald_resolve_extract_symbolsRecord0ChosenDefinitionSet.record
      refine (Straight.pass names_.1.2.2.2 _).trans ?_
      refine (Straight.pass names_.1.2.2.1 _).trans ?_
      refine (Straight.pass names_.1.2.1 _).trans ?_
      refine (Straight.pass (x := ClaimRows.fields (state g ⟨(back (1#usize, .Picked)).entries⟩ vs v)) ?_ _).trans ?_
      · refine (Straight.pass (x := state g ⟨(back (1#usize, .Picked)).entries⟩ vs v) ?_ _).trans rfl
        unfold bald_resolve_extract_chosen.Chosen.claim_ordered_name bald_resolve_extract_chosen.Chosen.claim_name
        refine (Straight.pass h1 _).trans ?_
        refine (Straight.pass h2 _).trans ?_
        refine (Straight.pass (x := true) picked _).trans rfl
      exact (Straight.pass put _).trans rfl
  · exact ⟨p, [], false, names_.2.2.1, (Straight.pass names_.2.2.2.1 _).trans rfl⟩

/-- The items of a member's rows, as the loop over its definitions takes them. -/
def pairs_at (r : Row) (k : Nat) (n : Std.Usize) : ScanRecord.Pairs := ⟨⟨⟨r.1, k⟩, ⟨r.2.2, k⟩⟩, n⟩

theorem pairs_next (r : Row) (k : Nat) (n n' : Std.Usize) (en : n'.val = n.val + 1) (x y) (hx : r.1.val[k]? = some x) (hy : r.2.2.val[k]? = some y) :
    core.iter.adapters.enumerate.IteratorEnumerate.next ScanRecord.pairs (pairs_at r k n) = ok (some (n, (x, y)), pairs_at r (k + 1) n') := by
  have lx : k < r.1.val.length := (List.getElem?_eq_some_iff.mp hx).1
  have ly : k < r.2.2.val.length := (List.getElem?_eq_some_iff.mp hy).1
  have zip : ScanRecord.pairs.next (pairs_at r k n).iter = ok (some (x, y), (pairs_at r (k + 1) n').iter) := by
    show core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
    refine (Straight.pass (ScanWitness.item_next r.1 k) _).trans ?_
    rw [hx, ite_eq_left lx]
    refine (Straight.pass (ScanWitness.item_next r.2.2 k) _).trans ?_
    rw [hy, ite_eq_left ly]
    rfl
  obtain ⟨m, add, -, em⟩ := Straight.plusSize n 1#usize (by show n.val + 1 ≤ _; rw [← en]; scalar_tac)
  have em : m = n' := UScalar.eq_of_val_eq (em.trans en.symm)
  subst em
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  refine (Straight.pass zip _).trans ?_
  exact (Straight.pass add _).trans rfl

theorem pairs_end (r : Row) (k : Nat) (n : Std.Usize) (hx : r.1.val[k]? = none) :
    ∃ last, core.iter.adapters.enumerate.IteratorEnumerate.next ScanRecord.pairs (pairs_at r k n) = ok (none, last) := by
  obtain ⟨last, zip⟩ : ∃ last, ScanRecord.pairs.next (pairs_at r k n).iter = ok (none, last) := by
    apply Exists.intro
    · show core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
      unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      refine (Straight.pass (ScanWitness.item_next r.1 k) _).trans ?_
      rw [hx]
      rfl
  refine ⟨⟨last, n⟩, ?_⟩
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  exact (Straight.pass zip _).trans rfl

/-- The definitions of either member that the scan loads. -/
theorem raised_ (t : LazyTable) (start : Std.Usize) (vs : alloc.vec.Vec Visit) (v : Visit) (p : Provided) (e : EntryRef) (asks : List EntryRef) (h : asks.length < 2) (i : Std.Usize)
    (known : (e = one ∧ i = 1#usize ∧ held_by p 1#usize = some (1#usize, .Picked)) ∨ e = two) :
    ∃ p' d', bald_resolve_extract_symbols.raise_and_record_definitions (ServeScan.writer (σ := Unit)) t (row e asks h) ⟨t.order, i, start, .Lld⟩ (state g p vs v) (.Sparse ⟨[]⟩) =
      ok (.Ok (), state g p' vs v, .Sparse ⟨d'⟩) := by
  let r := row e asks h
  obtain ⟨p', d', several_, multi, write⟩ := recorded t start vs v p e i known
  refine ⟨p', d', ?_⟩
  have plus (n : Std.Usize) (small : n.val < 2) : ∃ m, (n + 8#usize : Result Std.Usize) = ok m ∧ Std.Usize.wrapping_add n 8#usize = m ∧ m.val = n.val + 8 :=
    Straight.plusSize n 8#usize (by show n.val + 8 ≤ _; scalar_tac)
  have far_ (m : Std.Usize) (big : 8 ≤ m.val) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option EntryRef)) r.2.2 m = ok none := by
    have : r.2.2.val.length ≤ 2 := by simp [r, row]; omega
    simp only [core.slice.Slice.get]
    exact congrArg ok (List.getElem?_eq_none (by omega))
  unfold bald_resolve_extract_symbols.raise_and_record_definitions bald_resolve_extract_symbols.raise_with
  refine (Straight.pass (x := (⟨r.1, 0⟩ : core.slice.iter.Iter AppendRows.Symbol)) rfl _).trans ?_
  refine (Straight.pass (x := (pairs_at r 0 0#usize).iter) ((Straight.pass (x := (⟨r.2.2, 0⟩ : core.slice.iter.Iter (Option Name))) rfl _).trans rfl) _).trans ?_
  refine (Straight.pass (x := pairs_at r 0 0#usize) rfl _).trans ?_
  unfold bald_resolve_extract_symbols.raise_with_loop
  rw [unroll_loop]
  refine (Straight.pass (x := ControlFlow.cont (pairs_at r 1 1#usize, state g p' vs v, (.Sparse ⟨d'⟩ : ServeScan.Names))) ?_ _).trans ?_
  · obtain ⟨eight, a1, a2, e8⟩ := plus 0#usize (by decide)
    unfold bald_resolve_extract_symbols.raise_with_loop.body
    refine (Straight.pass (pairs_next r 0 0#usize 1#usize rfl (.StrongDef (spelling e)) (some e) (by simp [r, row]) (by simp [r, row])) _).trans ?_
    refine (Straight.pass (x := eight) (by first | exact a1 | exact congrArg ok a2) _).trans ?_
    refine (Straight.pass (far_ eight (by omega)) _).trans ?_
    refine (Straight.pass (x := ()) rfl _).trans ?_
    refine (Straight.pass (x := some Definition.Real) rfl _).trans ?_
    refine (Straight.pass (x := Definition.Real) ((Straight.pass (x := ()) rfl _).trans rfl) _).trans ?_
    refine (ite_eq_left rfl).trans ?_
    refine (Straight.pass multi _).trans ?_
    refine (Straight.pass write _).trans ?_
    exact (Straight.pass (x := none) rfl _).trans rfl
  · show loop _ _ = _
    rcases asks with - | ⟨a, - | ⟨b, bs⟩⟩
    · obtain ⟨last, stop⟩ := pairs_end r 1 1#usize (by simp [r, row])
      rw [unroll_loop]
      refine (Straight.pass (x := ControlFlow.done (.Ok (), state g p' vs v, (.Sparse ⟨d'⟩ : ServeScan.Names))) ?_ _).trans rfl
      unfold bald_resolve_extract_symbols.raise_with_loop.body
      exact (Straight.pass stop _).trans rfl
    · obtain ⟨last, stop⟩ := pairs_end r 2 2#usize (by simp [r, row])
      obtain ⟨nine, a1, a2, e9⟩ := plus 1#usize (by decide)
      rw [unroll_loop]
      refine (Straight.pass (x := ControlFlow.cont (pairs_at r 2 2#usize, state g p' vs v, (.Sparse ⟨d'⟩ : ServeScan.Names))) ?_ _).trans ?_
      · unfold bald_resolve_extract_symbols.raise_with_loop.body
        refine (Straight.pass (pairs_next r 1 1#usize 2#usize rfl (.StrongUndef (spelling a)) (some a) (by simp [r, row]) (by simp [r, row])) _).trans ?_
        refine (Straight.pass (x := nine) (by first | exact a1 | exact congrArg ok a2) _).trans ?_
        refine (Straight.pass (far_ nine (by rw [e9]; decide)) _).trans ?_
        refine (Straight.pass (x := ()) rfl _).trans ?_
        exact (Straight.pass (x := none) rfl _).trans rfl
      · show loop _ _ = _
        rw [unroll_loop]
        refine (Straight.pass (x := ControlFlow.done (.Ok (), state g p' vs v, (.Sparse ⟨d'⟩ : ServeScan.Names))) ?_ _).trans rfl
        unfold bald_resolve_extract_symbols.raise_with_loop.body
        exact (Straight.pass stop _).trans rfl
    · simp at h

theorem last_apart {t : SeedNeeds.Table} {fl : Slice Bool} (at_ : At archives t [user, near] fl) : fl.val[3]? = some false := by
  have inside := at_.inside 3 last rfl
  have := (not_congr (at_.flag 3 last rfl)).mpr (by decide)
  rw [List.getElem?_eq_getElem inside] at this ⊢
  simpa using this

/-- Input 1 asks for name 2, which input 3 has. -/
theorem queues {t : SeedNeeds.Table} {fl : Slice Bool} (at_ : At archives t [user, near] fl) (l : Bool) (l_ : l = false) :
    bald_resolve_extract_queue.QueueEntry.from_member t two 1#usize fl l = ok (some next) := by
  subst l_
  have pick : t.pick two 1#usize = ok (mem 4#u32) := (at_.steady 2 two 1#usize near rfl rfl).trans (pick_two _ _ _)
  obtain ⟨i, index, ei⟩ := ProviderPick.index_exact (mem 4#u32)
  have : i = 3#usize := UScalar.eq_of_val_eq ei
  subst this
  have off : Slice.index_usize fl 3#usize = ok false := by simp [Slice.index_usize, last_apart at_]
  unfold bald_resolve_extract_queue.QueueEntry.from_member
  refine (Straight.pass pick _).trans ?_
  refine (Straight.pass index _).trans ?_
  refine (Straight.pass off _).trans ?_
  refine (Straight.pass (x := t.order) rfl _).trans ?_
  refine (Straight.pass (MemberReference.blocks_free (by rw [at_.order]; rfl) 3#usize 1#usize) _).trans ?_
  exact (Straight.pass (x := (⟨two, some (mem 4#u32), mem 4#u32, false, false, false, false, false, false, false, false⟩ : SeedNeeds.Entry)) rfl _).trans rfl

theorem unmet_two {t : SeedNeeds.Table} {fl : Slice Bool} (at_ : At archives t [user, near] fl) {F : Type} (inst : core.ops.function.FnOnce F Unit Bool) (hidden : F) :
    EntryRef.unmet inst two t hidden = ok true := by
  obtain ⟨b, run, why⟩ := DrainChoice.unmet_exact inst hidden (d := ⟨near, ⟨2, false⟩, false⟩) (at_.bytes 2 next rfl) rfl (.inl ((at_.shared 2 two rfl).mp unshared))
  have : b = true := why.mpr (by decide +kernel)
  rw [← this]; exact run

/-- The references of input 1 go to the end of the queue. -/
theorem appended {t : SeedNeeds.Table} {fl : Slice Bool} (at_ : At archives t [user, near] fl) (vs : alloc.vec.Vec Visit)
    (queue : alloc.vec.Vec SeedNeeds.Entry) (cs : AppendRows.Causes) (hq : queue.val.length < 2) (hc : cs.val.length < 2) :
    ∃ queue' cs', (∀ p, bald_resolve_extract_symbols.append_rows false ScanWitness.names ScanWitness.rows t (state g p vs ⟨5#u32, 0#u32, 1#u32⟩) (row one [two]) [0#usize, 1#usize] () true 1#usize fl queue cs =
      ok (.Ok (), cs', queue')) ∧ queue'.val = queue.val ++ [next] := by
  obtain ⟨queue', put, eq⟩ := Straight.result (alloc.vec.Vec.push_spec queue next (by scalar_tac))
  obtain ⟨cs', put', -⟩ := Straight.result (alloc.vec.Vec.push_spec cs (spelling two, .File 0#u32) (by scalar_tac))
  refine ⟨queue', cs', fun p => ?_, eq⟩
  unfold bald_resolve_extract_symbols.append_rows
  refine (Straight.pass (r := bald_input_types.FileId.from_usize_unchecked 1#usize) (x := 0#u32) rfl _).trans ?_
  unfold bald_resolve_extract_symbols.append_rows_loop
  rw [unroll_loop]
  refine (Straight.pass (x := ControlFlow.cont (([1#usize] : List Std.Usize), queue, cs)) ?_ _).trans ?_
  · unfold bald_resolve_extract_symbols.append_rows_loop.body
    refine (Straight.pass (x := (some 0#usize, [1#usize])) rfl _).trans ?_
    refine (Straight.pass (x := .StrongDef (spelling one)) (by simp [Slice.index_usize]) _).trans ?_
    refine (Straight.pass (x := some one) (by simp [Slice.index_usize]) _).trans ?_
    rfl
  · show loop _ _ = _
    rw [unroll_loop]
    refine (Straight.pass (x := ControlFlow.cont (([] : List Std.Usize), queue', cs')) ?_ _).trans ?_
    · unfold bald_resolve_extract_symbols.append_rows_loop.body
      refine (Straight.pass (x := (some 1#usize, [])) rfl _).trans ?_
      refine (Straight.pass (x := .StrongUndef (spelling two)) (by simp [Slice.index_usize]) _).trans ?_
      refine (Straight.pass (x := some two) (by simp [Slice.index_usize]) _).trans ?_
      refine (Straight.pass (unmet_two at_ _ _) _).trans ?_
      refine (Straight.pass names_.2.2.2.1 _).trans ?_
      refine (Straight.pass (x := ([] : List Std.Usize)) rfl _).trans ?_
      refine (ite_eq_left rfl).trans ?_
      refine (ite_eq_left (by decide)).trans ?_
      refine (Straight.pass (x := t.order) rfl _).trans ?_
      refine (Straight.pass (x := false) ?_ _).trans ?_
      · rw [at_.order]
        exact unshadowed rfl ⟨_, rfl⟩ rfl (by
          refine (Straight.pass (x := (false, (row one [two]).2.1, 1#usize)) ?_ _).trans rfl
          refine (Straight.pass (x := false) ?_ _).trans rfl
          refine (Straight.pass (x := none) (by simp [core.slice.Slice.get]) _).trans rfl)
      refine (ite_eq_right (by decide)).trans ?_
      refine (Straight.pass (x := false) rfl _).trans ?_
      refine (Straight.pass (queues at_ false rfl) _).trans ?_
      refine (Straight.pass put _).trans ?_
      refine (ite_eq_left rfl).trans ?_
      refine (Straight.pass (x := none) rfl _).trans ?_
      refine (Straight.pass (x := spelling two) rfl _).trans ?_
      exact (Straight.pass put' _).trans rfl
    · show loop _ _ = _
      rw [unroll_loop]
      refine (Straight.pass (x := ControlFlow.done (.Ok (), cs', queue')) ?_ _).trans rfl
      unfold bald_resolve_extract_symbols.append_rows_loop.body
      exact (Straight.pass (x := (none, [])) rfl _).trans rfl
#print axioms appended
end PairWitness
