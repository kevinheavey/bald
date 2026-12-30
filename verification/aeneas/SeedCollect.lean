import SeedRows
import AppendRuns

/-! **`collect_object_seed` queues every strong reference of an object to a name in the archives**, in the order of its symbols, on one thread
and in chunks on several. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_input_types (ObjectFile)
open bald_resolve_extract_pipeline.bald_resolve_lazy_table (LazyTable)
open bald_resolve_extract_pipeline.bald_resolve_extract_queue (QueueEntry)
namespace SeedCollect
open PartialLoop (bound)
open SeedRows (Seed Keys Global Object_ first Kept Added Gets)
variable {σ : Type} [Foreign σ] [Calls σ]
private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

private theorem joined {T : Type} {a b : alloc.vec.Vec T} {p} (run : alloc.vec.Vec.append alloc.alloc.Global a b = ok p) : p.1.val = a.val ++ b.val := by
  obtain ⟨all, made, run⟩ := bound (show (do let all ← bald_par.vec (a.val ++ b.val); ok (all, alloc.vec.Vec.new _)) = ok p from run)
  cases ok_inj run
  exact ParLaws.vec_val made

theorem append_adds {seed part seed' : Seed} (run : bald_resolve_extract_seed_inputs.FileSeed.append_symbol_hits seed part = ok seed') :
    Gets seed seed' ⟨part.queue.val, part.shadows.val, part.definitions.val⟩ := by
  unfold bald_resolve_extract_seed_inputs.FileSeed.append_symbol_hits at run
  -- With overflow checks, a comparison of the two traces comes first.
  first
    | (obtain ⟨⟨_, _⟩, h1, run⟩ := bound run
       have h1 := joined h1)
    | (obtain ⟨_, _, run⟩ := bound run
       obtain ⟨⟨_, _⟩, h1, run⟩ := bound run
       have h1 := joined h1)
  obtain ⟨⟨_, _⟩, _, run⟩ := bound run
  obtain ⟨⟨_, _⟩, h3, run⟩ := bound run
  have h3 := joined h3
  obtain ⟨⟨_, _⟩, _, run⟩ := bound run
  obtain ⟨⟨_, _⟩, h2, run⟩ := bound run
  have h2 := joined h2
  repeat (obtain ⟨_, _, run⟩ := bound run)
  cases ok_inj run
  exact ⟨rfl, h1, h2, h3⟩

theorem append_loop : ∀ {parts : List Seed} {it : alloc.vec.into_iter.IntoIter Seed}, it.val = parts →
    ∀ {v v1 v2 o b b1 v3 v4 v5 v6 v7 b2 b3 b4 v8 v9 v10 r}, bald_resolve_extract_seed_inputs.collect_object_seed_loop1 it v v1 v2 o b b1 v3 v4 v5 v6 v7 b2 b3 b4 v8 v9 v10 = ok r →
      r.2.2.2.2.2.1 = b1 ∧ r.2.2.2.2.2.2.1.val = v3.val ++ (Added.all (parts.map fun p => ⟨p.queue.val, p.shadows.val, p.definitions.val⟩)).queue ∧
        r.2.2.2.2.2.2.2.2.1.val = v5.val ++ (Added.all (parts.map fun p => ⟨p.queue.val, p.shadows.val, p.definitions.val⟩)).names ∧
        r.2.1.val = v1.val ++ (Added.all (parts.map fun p => ⟨p.queue.val, p.shadows.val, p.definitions.val⟩)).raises := by
  intro parts
  induction parts with
  | nil =>
    intro it e v v1 v2 o b b1 v3 v4 v5 v6 v7 b2 b3 b4 v8 v9 v10 r run
    unfold bald_resolve_extract_seed_inputs.collect_object_seed_loop1 at run
    obtain ⟨c, one, rest⟩ := AppendRows.loop_ok run
    dsimp only at one
    unfold bald_resolve_extract_seed_inputs.collect_object_seed_loop1.body at one
    obtain ⟨⟨f, it'⟩, nx, one⟩ := bound one
    unfold alloc.vec.into_iter.IteratorIntoIter.next at nx
    split at nx
    · cases ok_inj nx
      cases ok_inj one
      have rest : _ = r := rest
      subst rest
      exact ⟨rfl, by simp [Added.all], by simp [Added.all], by simp [Added.all]⟩
    · rename_i h; rw [show it.val = [] from e] at h; cases h
  | cons p parts ih =>
    intro it e v v1 v2 o b b1 v3 v4 v5 v6 v7 b2 b3 b4 v8 v9 v10 r run
    unfold bald_resolve_extract_seed_inputs.collect_object_seed_loop1 at run
    obtain ⟨c, one, rest⟩ := AppendRows.loop_ok run
    dsimp only at one
    unfold bald_resolve_extract_seed_inputs.collect_object_seed_loop1.body at one
    obtain ⟨⟨f, it'⟩, nx, one⟩ := bound one
    unfold alloc.vec.into_iter.IteratorIntoIter.next at nx
    split at nx
    · rename_i h; rw [show it.val = p :: parts from e] at h; cases h
    · rename_i h
      rw [show it.val = p :: parts from e] at h
      injection h with h1 h2
      have e' : it'.val = parts := by
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj nx)
        rw [alloc.vec.Vec.from_val]; exact h2.symm
      cases ok_inj nx
      obtain ⟨seed, add, one⟩ := bound one
      cases ok_inj one
      obtain ⟨a2, a1, a3, a4⟩ := append_adds add
      have next := @ih _ e'
      unfold bald_resolve_extract_seed_inputs.collect_object_seed_loop1 at next
      obtain ⟨b1, b2, b3, b4⟩ := next rest
      refine ⟨b1.trans a2, ?_, ?_, ?_⟩
      · rw [b2, a1, ← h1]; simp [Added.all]
      · rw [b3, a3, ← h1]; simp [Added.all]
      · rw [b4, a4, ← h1]; simp [Added.all]

/-- Default versions of an object (`foo@@V`) are definitions, and queue nothing. -/
theorem default_versions {t : LazyTable} {keys : Keys} {obj : ObjectFile (σ := σ)} {file : Std.Usize} {seed seed' : Seed}
    (run : bald_resolve_extract_seed_inputs.define_default_versions (σ := σ) keys file obj t seed = ok seed') : ∃ es ds, Gets seed seed' ⟨[], es, ds⟩ := by
  unfold bald_resolve_extract_seed_inputs.define_default_versions at run
  obtain ⟨it, _, run⟩ := bound run
  obtain ⟨r, loop_, run⟩ := bound run
  have kept : r.2.2.2.2.2.1 = seed.trace ∧ r.2.2.2.2.2.2.1.val = seed.queue.val ∧ (∃ es, r.2.2.2.2.2.2.2.2.1.val = seed.shadows.val ++ es) ∧ ∃ ds, r.2.1.val = seed.definitions.val ++ ds := by
    clear run
    unfold bald_resolve_extract_seed_inputs.define_default_versions_loop at loop_
    refine PartialLoop.returns (inv := fun x => x.2.2.2.2.2.2.1 = seed.trace ∧ x.2.2.2.2.2.2.2.1.val = seed.queue.val ∧ (∃ es, x.2.2.2.2.2.2.2.2.2.1.val = seed.shadows.val ++ es) ∧ ∃ ds, x.2.2.1.val = seed.definitions.val ++ ds)
      (post := fun r => r.2.2.2.2.2.1 = seed.trace ∧ r.2.2.2.2.2.2.1.val = seed.queue.val ∧ (∃ es, r.2.2.2.2.2.2.2.2.1.val = seed.shadows.val ++ es) ∧ ∃ ds, r.2.1.val = seed.definitions.val ++ ds) ?_ ⟨rfl, rfl, ⟨[], by simp⟩, [], by simp⟩ loop_
    clear loop_
    rintro ⟨it, v, v1, v2, o, b, b1, v3, v4, v5, v6, v7, b2, b3, v8, v9, v10⟩ c ⟨h1, h2, ⟨es, h3⟩, ds, h4⟩ one
    dsimp only at h1 h2 h3 h4 one
    unfold bald_resolve_extract_seed_inputs.define_default_versions_loop.body at one
    obtain ⟨⟨next, it'⟩, _, one⟩ := bound one
    cases next with
    | none => cases ok_inj one; exact ⟨h1, h2, ⟨es, h3⟩, ds, h4⟩
    | some p =>
      obtain ⟨found, _, one⟩ := bound one
      cases found with
      | none => cases ok_inj one; exact ⟨h1, h2, ⟨es, h3⟩, ds, h4⟩
      | some e =>
        obtain ⟨_, _, one⟩ := bound one
        obtain ⟨_, _, one⟩ := bound one
        obtain ⟨s, def_, one⟩ := bound one
        cases ok_inj one
        obtain ⟨_, _, _, _, _, _, a1, a2, a3, a4⟩ := SeedRows.define_marks def_
        exact ⟨a1.trans h1, by rw [a2, h2]; simp, ⟨_, by rw [a3, h3, List.append_assoc]⟩, _, by rw [a4, h4, List.append_assoc]⟩
  cases ok_inj run
  obtain ⟨h1, h2, ⟨es, h3⟩, ds, h4⟩ := kept
  exact ⟨es, ds, h1, by simp [h2], h3, h4⟩

/-- The chunks of `n` numbers below `g`. -/
theorem chunks_join {P : Nat → Added → Prop} {n g k : Nat} (pos : 0 < n) (all : g ≤ k * n) {parts : List Added}
    (each : List.Forall₂ (fun i q => ∃ qss, q = Added.all qss ∧ List.Forall₂ P (List.range' (i * n) (min ((i + 1) * n) g - i * n)) qss) (List.range k) parts) :
    ∃ qss, Added.all parts = Added.all qss ∧ List.Forall₂ P (List.range g) qss := by
  have cut := ParLaws.cut_flatten n pos k (List.range g) (by rw [List.length_range]; exact all)
  have piece (i : Nat) : List.range' (i * n) (min ((i + 1) * n) g - i * n) = ((List.range g).drop (i * n)).take n := by
    refine List.ext_getElem? fun m => ?_
    rw [List.getElem?_take, List.getElem?_drop]
    have wide : (i + 1) * n = i * n + n := by rw [Nat.add_mul, Nat.one_mul]
    by_cases h : m < n
    · rw [ite_eq_left h]
      by_cases h' : i * n + m < g
      · rw [List.getElem?_range h', List.getElem?_range' (by rw [wide]; omega)]; simp
      · rw [List.getElem?_eq_none (by rw [List.length_range', wide]; omega), List.getElem?_eq_none (by rw [List.length_range]; omega)]
    · rw [ite_eq_right h, List.getElem?_eq_none (by rw [List.length_range', wide]; omega)]
  simp only [piece] at each
  rw [← cut]
  generalize List.range k = is at each ⊢
  clear cut all piece
  induction each with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons one _ ih =>
    obtain ⟨a, rfl, ha⟩ := one
    obtain ⟨b, hb, rest⟩ := ih
    exact ⟨a ++ b, by rw [Added.all_cons, hb, Added.all_append], List.rel_append ha rest⟩

theorem min_val (a b : Std.Usize) : (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  simp only [core.cmp.impls.OrdUsize.min]
  split <;> scalar_tac

/-- Without overflow checks the difference wraps only below zero. -/
theorem less {a b c : Std.Usize} (h : lift (Std.Usize.wrapping_sub a b) = ok c) (le : b.val ≤ a.val) : c.val = a.val - b.val := by
  rw [← (ok_inj h : _ = c), Std.Usize.wrapping_sub_val_eq]
  have ha : a.val < UScalar.size .Usize := by simpa [UScalar.size_def] using a.hBounds
  rw [show a.val + (UScalar.size .Usize - b.val) = a.val - b.val + UScalar.size .Usize by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- A thread takes 2^15 symbols at a time. -/
theorem chunk_exact : ∃ n : Std.Usize, bald_resolve_extract_seed_inputs.SEED_CHUNK = ok n ∧ n.val = 2^15 := by
  have bits : (15#i32 : Std.I32).toNat < UScalarTy.Usize.numBits := by
    show 15 < System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  refine ⟨⟨(1#usize : Std.Usize).bv <<< 15⟩, ?_, ?_⟩
  · unfold bald_resolve_extract_seed_inputs.SEED_CHUNK
    first
      | exact Straight.shl _ _ ⟨by decide, bits⟩
      | exact congrArg ok (UScalar.eq_of_val_eq rfl)
  · show ((1#usize : Std.Usize).bv <<< 15).toNat = 2^15
    rw [BitVec.toNat_shiftLeft, show ((1#usize : Std.Usize).bv).toNat = 1 from rfl]
    show 1 <<< 15 % 2 ^ System.Platform.numBits = 2^15
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

/-- **An object's references to names in the archives are all queued. Its definitions of names whose first member comes before it are noted, and the others
are to go into the table**, all in the order of its symbols. Default versions come first. The link has no `--wrap`. -/
theorem seeds_exact {R : Type} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))} {rename : R} {par} {t : LazyTable} {keys : Keys} {obj : ObjectFile (σ := σ)}
    (known : Object_ keys obj) {file : Std.Usize} {seed seed' : Seed}
    (run : bald_resolve_extract_seed_inputs.collect_object_seed (σ := σ) false names par keys file obj t rename false seed = ok seed') :
    ∃ es ds qss, Gets seed seed' ⟨(Added.all qss).queue, es ++ (Added.all qss).names, ds ++ (Added.all qss).raises⟩ ∧ (obj.versioned_globals = false → es = [] ∧ ds = []) ∧
      List.Forall₂ (Global t keys obj file (first obj)) (List.range (obj.symbols.val.length - first obj)) qss := by
  unfold bald_resolve_extract_seed_inputs.collect_object_seed at run
  have run := (Straight.pass rfl _).symm.trans run
  obtain ⟨r, head, run⟩ := bound run
  obtain ⟨v, v1, v2, o, tw, tr, v3, v4, v5, v6, v7, b, b1, v8, v9, v10⟩ := r
  have kept : tr = seed.trace ∧ v3.val = seed.queue.val ∧ ∃ es ds, v5.val = seed.shadows.val ++ es ∧ v1.val = seed.definitions.val ++ ds ∧ (obj.versioned_globals = false → es = [] ∧ ds = []) := by
    clear run
    split at head
    · rename_i versioned
      obtain ⟨s, versions, head⟩ := bound head
      cases ok_inj head
      obtain ⟨es, ds, h1, h2, h3, h4⟩ := default_versions versions
      exact ⟨h1, by simpa using h2, es, ds, h3, h4, fun h => by rw [h] at versioned; cases versioned⟩
    · cases ok_inj head
      exact ⟨rfl, rfl, [], [], by simp, by simp, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨rfl, own, es, ds, behind, ahead, plain⟩ := kept
  dsimp only at run
  simp only [Bool.false_eq_true, ite_false] at run
  have fg := SeedRows.first_exact obj
  have le : first obj ≤ obj.symbols.val.length := Nat.min_le_right _ _
  obtain ⟨g, sub, run⟩ := bound run
  have eg : g.val = obj.symbols.val.length - first obj := by
    have is_len : (Slice.len obj.symbols).val = obj.symbols.val.length := by simp [Slice.len]
    first
      | exact (less sub (by rw [fg, is_len]; exact le)).trans (by rw [fg, is_len])
      | (obtain ⟨g', h1, h2⟩ := Straight.result (Std.Usize.sub_spec (x := Slice.len obj.symbols) (y := core.cmp.impls.OrdUsize.min obj.first_global (Slice.len obj.symbols)) (by rw [fg, is_len]; exact le))
         cases ok_inj (h1.symm.trans sub)
         omega)
  obtain ⟨n, size, run⟩ := bound run
  by_cases small : g ≤ n
  · have run := (ite_eq_left small).symm.trans run
    have zero : (0#usize : Std.Usize).val = 0 := rfl
    obtain ⟨qss, ⟨h1, h2, h3, h4⟩, each⟩ := SeedRows.scanned known (by rw [zero]; omega) (by omega) run
    rw [zero, eg, Nat.sub_zero, ← List.range_eq_range'] at each
    exact ⟨es, ds, qss, ⟨h1, by rw [h2, own], by rw [h3, behind, List.append_assoc], by rw [h4, ahead, List.append_assoc]⟩, plain, each⟩
  · have run := (ite_eq_right small).symm.trans run
    have en : n.val = 2^15 := by
      obtain ⟨_, is, e⟩ := chunk_exact
      cases ok_inj (is.symm.trans size)
      exact e
    have pos : 0 < n.val := by rw [en]; decide
    obtain ⟨k, ceil, run⟩ := bound run
    obtain ⟨many, few⟩ : g.val ≤ k.val * n.val ∧ k.val * n.val < g.val + n.val := by
      obtain ⟨z, h1, h2⟩ := Straight.result (UScalar.div_ceil.spec_bounds g n (by omega))
      cases ok_inj (h1.symm.trans ceil)
      exact h2
    have run := (Straight.pass (x := (⟨par, ⟨0#usize, k⟩⟩ : rayon.range.Iter Std.Usize)) rfl _).symm.trans run
    have run := (Straight.pass rfl _).symm.trans run
    obtain ⟨chunks, collected, run⟩ := bound run
    have run := (Straight.pass rfl _).symm.trans run
    obtain ⟨r, loop_, run⟩ := bound run
    obtain ⟨a1, a2, a3, a4⟩ := append_loop rfl loop_
    cases ok_inj run
    refine ⟨es, ds, ?_⟩
    have pieces := AppendRuns.each_back (P := fun i (s : Seed) => ∃ qss, (⟨s.queue.val, s.shadows.val, s.definitions.val⟩ : Added) = Added.all qss ∧
        List.Forall₂ (Global t keys obj file (first obj)) (List.range' (i.val * n.val) (min ((i.val + 1) * n.val) g.val - i.val * n.val)) qss)
      (ParLaws.collect_map (ParLaws.gives_numbers par ⟨0#usize, k⟩) _ _ collected) fun i mem s call => by
        first
          | replace call : (do
              let fs ← bald_resolve_extract_seed_inputs.FileSeed.Insts.CoreDefaultDefault.default
              let i2 ← bald_resolve_extract_seed_inputs.SEED_CHUNK
              let i3 ← i * i2
              let i4 ← i + 1#usize
              let i5 ← i4 * i2
              let i6 ← lift (core.cmp.impls.OrdUsize.min i5 g)
              bald_resolve_extract_seed_inputs.scan_symbols (σ := σ) false keys file obj t ⟨i3, i6⟩ { fs with track_weak := tw, trace := seed.trace }) = ok s := call
          | replace call : (do
              let fs ← bald_resolve_extract_seed_inputs.FileSeed.Insts.CoreDefaultDefault.default
              let i2 ← bald_resolve_extract_seed_inputs.SEED_CHUNK
              let i3 ← lift (Std.Usize.wrapping_mul i i2)
              let i4 ← lift (Std.Usize.wrapping_add i 1#usize)
              let i5 ← lift (Std.Usize.wrapping_mul i4 i2)
              let i6 ← lift (core.cmp.impls.OrdUsize.min i5 g)
              bald_resolve_extract_seed_inputs.scan_symbols (σ := σ) false keys file obj t ⟨i3, i6⟩ { fs with track_weak := tw, trace := seed.trace }) = ok s := call
        obtain ⟨fs, start, call⟩ := bound call
        have empty : fs.queue.val = [] ∧ fs.shadows.val = [] ∧ fs.definitions.val = [] := by
          unfold bald_resolve_extract_seed_inputs.FileSeed.Insts.CoreDefaultDefault.default at start
          obtain ⟨ds, no_definition, start⟩ := bound start
          obtain ⟨n, none', start⟩ := bound start
          obtain ⟨_, _, start⟩ := bound start
          obtain ⟨_, _, start⟩ := bound start
          obtain ⟨q, none_, start⟩ := bound start
          obtain ⟨_, _, start⟩ := bound start
          obtain ⟨_, _, start⟩ := bound start
          obtain ⟨_, _, start⟩ := bound start
          obtain ⟨_, _, start⟩ := bound start
          cases ok_inj start
          cases ok_inj (show ok (alloc.vec.Vec.new _) = ok q from none_)
          cases ok_inj (show ok (alloc.vec.Vec.new _) = ok n from none')
          cases ok_inj (show ok (alloc.vec.Vec.new _) = ok ds from no_definition)
          exact ⟨rfl, rfl, rfl⟩
        obtain ⟨n', size', call⟩ := bound call
        cases ok_inj (size.symm.trans size')
        obtain ⟨lo, h3, call⟩ := bound call
        obtain ⟨j, h4, call⟩ := bound call
        obtain ⟨top, h5, call⟩ := bound call
        obtain ⟨hi, h6, call⟩ := bound call
        have below : i.val < k.val := by
          obtain ⟨m, rfl⟩ := (List.mem_ofFn ..).mp mem
          have := m.isLt
          simpa using this
        have wide : (i.val + 1) * n.val = i.val * n.val + n.val := by rw [Nat.add_mul, Nat.one_mul]
        have last : (i.val + 1) * n.val ≤ k.val * n.val := Nat.mul_le_mul_right n.val below
        have room := known.room
        have small_ : i.val ≤ i.val * n.val := Nat.le_mul_of_pos_right _ pos
        have e3 : lo.val = i.val * n.val := by
          first
            | exact ParseRun.times h3
            | exact ParseRun.scaled h3 (by omega)
        have e4 : j.val = i.val + 1 := by
          first
            | exact ParseRun.plus h4
            | exact ParseRun.wrapped (m := Slice.len obj.symbols) h4 (by simp only [Slice.len]; show i.val + 1 ≤ obj.symbols.val.length; omega)
        have e5 : top.val = (i.val + 1) * n.val := by
          first
            | rw [ParseRun.times h5, e4]
            | rw [ParseRun.scaled h5 (by rw [e4]; omega), e4]
        have e6 : hi.val = min top.val g.val := by
          cases ok_inj h6
          exact min_val _ _
        have reach : lo.val ≤ hi.val := by
          have := Nat.mul_le_mul_right n.val below
          rw [e6, e5, e3]
          change (i.val + 1) * n.val ≤ _ at this
          omega
        obtain ⟨qss, ⟨_, h, h', h''⟩, each⟩ := SeedRows.scanned known reach (by omega) call
        rw [e6, e3, e5] at each
        exact ⟨qss, by rw [h, h', h'']; simp [empty.1, empty.2.1, empty.2.2], each⟩
    obtain ⟨qss, h, each⟩ := chunks_join (P := Global t keys obj file (first obj)) (n := n.val) (g := g.val) (k := k.val) pos many (parts := chunks.val.map fun s => ⟨s.queue.val, s.shadows.val, s.definitions.val⟩) (by
      have items : List.range k.val = (rayon.range.IterUsize.items ⟨0#usize, k⟩).map (·.val) := by
        refine List.ext_getElem (by simp [rayon.range.IterUsize.items]) fun m h1 h2 => ?_
        simp [rayon.range.IterUsize.items]
      rw [items, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact pieces)
    rw [h] at a2 a3 a4
    exact ⟨qss, ⟨a1, by rw [a2, own], by rw [a3, behind, List.append_assoc], by rw [a4, ahead, List.append_assoc]⟩, plain, eg ▸ each⟩
#print axioms seeds_exact
end SeedCollect
