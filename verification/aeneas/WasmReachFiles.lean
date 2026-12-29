import WasmReachWalk

/-! What files keep before the walk. Each file has its roots queued, except an archive member under `--gc-sections`, which waits. Without
garbage collection, all that no COMDAT group drops is marked, with what it references queued. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReach
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The definitions of a file in `rows` are marked, and what they reference is queued. -/
structure Filled (o : Object) (rows : List Chunk) (oi : Std.Usize) (q q' : List Ref) (d d' : Reachable) : Prop where
  good : Good d'
  queue : ∀ r ∈ q, r ∈ q'
  marks : ∀ r, held d r → held d' r
  new : ∀ r, held d' r → held d r ∨ r.1 = oi ∧ ∃ c, rows[r.2.val]? = some c ∧ ∀ n ∈ named (relocsOf o c), (oi, n) ∈ q'

/-- All that a file has of a kind. -/
def All (dropped : α → Bool) (rows : List α) (oi : Std.Usize) (p : Ref → Prop) (n : Nat) : Prop :=
  ∀ (i : Std.Usize) c, i.val < n → rows[i.val]? = some c → dropped c = false → p (oi, i)

omit [Foreign σ] [Calls σ] in
theorem All.next {dropped : α → Bool} {rows : List α} {oi i : Std.Usize} {p p' : Ref → Prop} {n : Nat} {c : α} (h : All dropped rows oi p n)
    (up : ∀ r, p r → p' r) (count : i.val = n) (at_ : rows[n]? = some c) (now : dropped c = false → p' (oi, i)) : All dropped rows oi p' (n+1) := by
  intro j c' lt hc on
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | e
  · exact up _ (h j c' lt hc on)
  · have : j = i := UScalar.eq_of_val_eq (by rw [e, count])
    subst this
    rw [e] at hc
    cases Option.some.inj (hc.symm.trans at_)
    exact now on

omit [Foreign σ] [Calls σ] in
theorem All.done {dropped : α → Bool} {rows : List α} {oi : Std.Usize} {p : Ref → Prop} {n : Nat} (h : All dropped rows oi p n)
    (out : rows.length ≤ n) : All dropped rows oi p rows.length := fun i c lt hc on => h i c (Nat.lt_of_lt_of_le lt out) hc on

omit [Calls σ] in
/-- One more definition is marked. -/
theorem Filled.step {o : Object} {rows : List Chunk} {oi i : Std.Usize} {q : List Ref} {q1 q2 : Queue} {d d1 d2 : Reachable} {b} {c : Chunk}
    (h : Filled o rows oi q q1.val d d1) (at_ : rows[i.val]? = some c)
    (hi : bald_wasm_values.reachable.Reachable.insert d1 (oi, i) = ok (b, d2)) (hq : reach.push_relocs q1 o oi c = ok q2) :
    Filled o rows oi q q2.val d d2 ∧ held d2 (oi, i) ∧ ∀ r, held d1 r → held d2 r := by
  obtain ⟨good, exact_, _⟩ := insert_exact h.good hi
  have hq := relocs_exact hq
  have more : ∀ r ∈ q1.val, r ∈ q2.val := fun r h => by rw [hq]; exact List.mem_append_left _ h
  have up : ∀ r, held d1 r → held d2 r := fun r h => (exact_ r).mpr (.inr h)
  refine ⟨⟨good, fun r m => more r (h.queue r m), fun r m => up r (h.marks r m), fun r m => ?_⟩, (exact_ _).mpr (.inl rfl), up⟩
  rcases (exact_ _).mp m with rfl | m
  · refine .inr ⟨rfl, c, at_, fun n mem => ?_⟩
    rw [hq]; exact List.mem_append_right _ (List.mem_map_of_mem mem)
  · exact (h.new r m).imp id fun ⟨e, c, hc, all⟩ => ⟨e, c, hc, fun n mem => more _ (all n mem)⟩

omit [Foreign σ] [Calls σ] in
theorem Filled.start [Foreign σ] {o : Object} {rows : List Chunk} {oi : Std.Usize} {q : List Ref} {d : Reachable} (good : Good d) : Filled o rows oi q q d d :=
  ⟨good, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩

omit [Calls σ] in
theorem whole_code_ok {q q' : Queue} {d d' : Reachable} {o : Object} {oi : Std.Usize} (good : Good d)
    (run : roots.whole_code q d o oi = ok (q', d')) :
    Filled o o.code.val oi q.val q'.val d d' ∧ All (·.discarded) o.code.val oi (held d') o.code.val.length := by
  unfold roots.whole_code at run
  obtain ⟨i, h1, run⟩ := bound run
  obtain ⟨it, h2, run⟩ := bound run
  cases ok_inj h1
  cases ok_inj h2
  unfold roots.whole_code_loop at run
  refine PartialLoop.returns (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Chunk) × Queue × Reachable =>
      x.1.iter.slice.val = o.code.val ∧ x.1.count.val = x.1.iter.i ∧ Filled o o.code.val oi q.val x.2.1.val d x.2.2 ∧
      All (·.discarded) o.code.val oi (held x.2.2) x.1.iter.i)
    (fun y => Filled o o.code.val oi q.val y.1.val d y.2 ∧ All (·.discarded) o.code.val oi (held y.2) o.code.val.length) ?_
    ⟨by simp [alloc.vec.Vec.deref], rfl, .start good, fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩ run
  rintro ⟨it, q1, d1⟩ x ⟨same, count, filled, past⟩ step
  dsimp only at same count filled past step
  unfold roots.whole_code_loop.body at step
  obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
  rcases next_counted count hn with ⟨rfl, out⟩ | ⟨c, rfl, at_, next, count1⟩
  · cases ok_inj step
    rw [same] at out
    exact ⟨filled, past.done out⟩
  rw [same] at at_
  simp only [uncurry] at step
  split at step
  next gone =>
    cases ok_inj step
    refine ⟨by rw [next]; exact same, by rw [count1, next], filled, ?_⟩
    rw [next]
    exact past.next (fun _ h => h) count at_ fun on => by rw [gone] at on; cases on
  next =>
    obtain ⟨⟨b, d2⟩, hi, step⟩ := bound step
    obtain ⟨q2, hq, step⟩ := bound step
    cases ok_inj step
    obtain ⟨filled, now, up⟩ := filled.step (by rw [count]; exact at_) hi hq
    refine ⟨by rw [next]; exact same, by rw [count1, next], filled, ?_⟩
    rw [next]
    exact past.next up count at_ fun _ => now

omit [Calls σ] in
theorem whole_data_ok {q q' : Queue} {d d' : Reachable} {o : Object} {oi : Std.Usize} (good : Good d)
    (run : roots.whole_data q d o oi = ok (q', d')) :
    Filled o o.data.val oi q.val q'.val d d' ∧ All (·.discarded) o.data.val oi (held d') o.data.val.length := by
  unfold roots.whole_data at run
  obtain ⟨i, h1, run⟩ := bound run
  obtain ⟨it, h2, run⟩ := bound run
  cases ok_inj h1
  cases ok_inj h2
  unfold roots.whole_data_loop at run
  refine PartialLoop.returns (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Chunk) × Queue × Reachable =>
      x.1.iter.slice.val = o.data.val ∧ x.1.count.val = x.1.iter.i ∧ Filled o o.data.val oi q.val x.2.1.val d x.2.2 ∧
      All (·.discarded) o.data.val oi (held x.2.2) x.1.iter.i)
    (fun y => Filled o o.data.val oi q.val y.1.val d y.2 ∧ All (·.discarded) o.data.val oi (held y.2) o.data.val.length) ?_
    ⟨by simp [alloc.vec.Vec.deref], rfl, .start good, fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩ run
  rintro ⟨it, q1, d1⟩ x ⟨same, count, filled, past⟩ step
  dsimp only at same count filled past step
  unfold roots.whole_data_loop.body at step
  obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
  rcases next_counted count hn with ⟨rfl, out⟩ | ⟨c, rfl, at_, next, count1⟩
  · cases ok_inj step
    rw [same] at out
    exact ⟨filled, past.done out⟩
  rw [same] at at_
  simp only [uncurry] at step
  split at step
  next gone =>
    cases ok_inj step
    refine ⟨by rw [next]; exact same, by rw [count1, next], filled, ?_⟩
    rw [next]
    exact past.next (fun _ h => h) count at_ fun on => by rw [gone] at on; cases on
  next =>
    obtain ⟨⟨b, d2⟩, hi, step⟩ := bound step
    obtain ⟨q2, hq, step⟩ := bound step
    cases ok_inj step
    obtain ⟨filled, now, up⟩ := filled.step (by rw [count]; exact at_) hi hq
    refine ⟨by rw [next]; exact same, by rw [count1, next], filled, ?_⟩
    rw [next]
    exact past.next up count at_ fun _ => now

/-- A set gets more marks, all of file `oi`. -/
def More (oi : Std.Usize) (d d' : Marked) : Prop := ∀ r, (Marked.has d r → Marked.has d' r) ∧ (Marked.has d' r → Marked.has d r ∨ r.1 = oi)

theorem More.refl {oi : Std.Usize} (d : Marked) : More oi d d := fun _ => ⟨id, .inl⟩

theorem More.add {oi i : Std.Usize} {d d1 d2 : Marked} (h : More oi d d1) (set : ∀ q, Marked.has d2 q ↔ q = (oi, i) ∨ Marked.has d1 q) : More oi d d2 :=
  fun r => ⟨fun m => (set r).mpr (.inr ((h r).1 m)), fun m => ((set r).mp m).elim (fun e => .inr (by rw [e])) (h r).2⟩

omit [Calls σ] in
theorem whole_tags_ok {d d' : Marked} {o : Object} {oi : Std.Usize} (run : roots.whole_tags d o oi = ok d') :
    More oi d d' ∧ All id o.discarded_tags.val oi (Marked.has d') o.discarded_tags.val.length := by
  unfold roots.whole_tags at run
  obtain ⟨i, h1, run⟩ := bound run
  obtain ⟨it, h2, run⟩ := bound run
  cases ok_inj h1
  cases ok_inj h2
  unfold roots.whole_tags_loop at run
  refine PartialLoop.returns (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Bool) × Marked =>
      x.1.iter.slice.val = o.discarded_tags.val ∧ x.1.count.val = x.1.iter.i ∧ More oi d x.2 ∧
      All id o.discarded_tags.val oi (Marked.has x.2) x.1.iter.i)
    (fun y => More oi d y ∧ All id o.discarded_tags.val oi (Marked.has y) o.discarded_tags.val.length) ?_
    ⟨by simp [alloc.vec.Vec.deref], rfl, .refl _, fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩ run
  rintro ⟨it, d1⟩ x ⟨same, count, le, past⟩ step
  dsimp only at same count le past step
  unfold roots.whole_tags_loop.body at step
  obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
  rcases next_counted count hn with ⟨rfl, out⟩ | ⟨c, rfl, at_, next, count1⟩
  · cases ok_inj step
    rw [same] at out
    exact ⟨le, past.done out⟩
  rw [same] at at_
  simp only [uncurry] at step
  split at step
  next gone =>
    cases ok_inj step
    refine ⟨by rw [next]; exact same, by rw [count1, next], le, ?_⟩
    rw [next]
    exact past.next (fun _ h => h) count at_ fun on => by simp [gone] at on
  next =>
    obtain ⟨⟨b, d2⟩, hi, step⟩ := bound step
    cases ok_inj step
    have set := set_exact hi
    have up : ∀ r, (Marked.has d1) r → (Marked.has d2) r := fun r h => (set r).mpr (.inr h)
    refine ⟨by rw [next]; exact same, by rw [count1, next], le.add set, ?_⟩
    rw [next]
    exact past.next up count at_ fun _ => (set _).mpr (.inl rfl)

/-- What a global's initializer and relocations name is queued. -/
theorem whole_globals_ok {q q' : Queue} {d d' : Marked} {o : Object} {oi : Std.Usize}
    (run : roots.whole_globals q d o oi = ok (.Ok (), q', d')) :
    (∀ r ∈ q.val, r ∈ q'.val) ∧ More oi d d' ∧ All (·.discarded) o.defined_globals.val oi (Marked.has d') o.defined_globals.val.length := by
  unfold roots.whole_globals at run
  obtain ⟨i, h1, run⟩ := bound run
  obtain ⟨it, h2, run⟩ := bound run
  cases ok_inj h1
  cases ok_inj h2
  unfold roots.whole_globals_loop at run
  refine PartialLoop.returns (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Chunk) × Queue × Marked =>
      x.1.iter.slice.val = o.defined_globals.val ∧ x.1.count.val = x.1.iter.i ∧ (∀ r ∈ q.val, r ∈ x.2.1.val) ∧ More oi d x.2.2 ∧
      All (·.discarded) o.defined_globals.val oi (Marked.has x.2.2) x.1.iter.i)
    (fun y : core.result.Result Unit anyhow.Error × Queue × Marked => y.1 = .Ok () → (∀ r ∈ q.val, r ∈ y.2.1.val) ∧ More oi d y.2.2 ∧
      All (·.discarded) o.defined_globals.val oi (Marked.has y.2.2) o.defined_globals.val.length) ?_
    ⟨by simp [alloc.vec.Vec.deref], rfl, fun _ h => h, .refl _, fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩ run rfl
  rintro ⟨it, q1, d1⟩ x ⟨same, count, more, le, past⟩ step
  dsimp only at same count more le past step
  unfold roots.whole_globals_loop.body at step
  obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
  rcases next_counted count hn with ⟨rfl, out⟩ | ⟨c, rfl, at_, next, count1⟩
  · cases ok_inj step
    rw [same] at out
    exact fun _ => ⟨more, le, past.done out⟩
  rw [same] at at_
  simp only [uncurry] at step
  split at step
  next gone =>
    cases ok_inj step
    refine ⟨by rw [next]; exact same, by rw [count1, next], more, le, ?_⟩
    rw [next]
    exact past.next (fun _ h => h) count at_ fun on => by rw [gone] at on; cases on
  next =>
    obtain ⟨⟨b, d2⟩, hi, step⟩ := bound step
    obtain ⟨⟨r1, q2⟩, hp, step⟩ := bound step
    obtain ⟨cf, hc, step⟩ := bound step
    cases r1 with
    | Err e =>
      cases ok_inj hc
      obtain ⟨r2, h, step⟩ := bound step
      cases ok_inj step
      exact fun e => (residual_err h _ e).elim
    | Ok u =>
      cases ok_inj hc
      obtain ⟨q3, hq, step⟩ := bound step
      cases ok_inj step
      have set := set_exact hi
      have up : ∀ r, (Marked.has d1) r → (Marked.has d2) r := fun r h => (set r).mpr (.inr h)
      have hq := relocs_exact (o := o) hq
      refine ⟨by rw [next]; exact same, by rw [count1, next], fun r h => ?_, le.add set, ?_⟩
      · rw [hq]; exact List.mem_append_left _ (push_initializer_ok (o := o) hp r (more r h))
      · rw [next]
        exact past.next up count at_ fun _ => (set _).mpr (.inl rfl)

omit [Calls σ] in
theorem whole_customs_ok {T : Type} {inst : core.ops.function.Fn T Str Bool} {describes : T} {q q' : Queue} {o : Object} {oi : Std.Usize}
    (run : roots.whole_customs inst q o oi describes = ok q') : ∀ r ∈ q.val, r ∈ q'.val := by
  unfold roots.whole_customs at run
  obtain ⟨it, h1, run⟩ := bound run
  unfold roots.whole_customs_loop at run
  refine PartialLoop.returns (fun x : _ × Queue => ∀ r ∈ q.val, r ∈ x.2.val) (fun y => ∀ r ∈ q.val, r ∈ y.val) ?_ (fun _ h => h) run
  rintro ⟨it1, q1⟩ x inv step
  dsimp only at inv step
  unfold roots.whole_customs_loop.body at step
  obtain ⟨⟨o1, it2⟩, _, step⟩ := bound step
  cases o1 with
  | none => cases ok_inj step; exact inv
  | some c =>
    simp only [uncurry] at step
    split at step
    · cases ok_inj step; exact inv
    · obtain ⟨s1, _, step⟩ := bound step
      obtain ⟨b, _, step⟩ := bound step
      split at step
      · cases ok_inj step; exact inv
      · obtain ⟨q2, hq, step⟩ := bound step
        cases ok_inj step
        have hq := relocs_exact (o := o) hq
        intro r h
        dsimp only
        rw [hq]; exact List.mem_append_left _ (inv r h)

/-- Everything that no COMDAT group drops from the file is marked. -/
structure Whole (o : Object) (oi : Std.Usize) (m : Marks) : Prop where
  code : All (·.discarded) o.code.val oi (held m.code) o.code.val.length
  data : All (·.discarded) o.data.val oi (held m.data) o.data.val.length
  globals : All (·.discarded) o.defined_globals.val oi (Marked.has m.globals) o.defined_globals.val.length
  tags : All id o.discarded_tags.val oi (Marked.has m.tags) o.discarded_tags.val.length

/-- What marking files does to the marks and the queue. -/
structure Grown (objs : List Object) (res : Ref → Ref) (q q' : List Ref) (m m' : Marks) (files : Std.Usize → Prop) : Prop where
  inv : Inv objs res q' m'
  le : Le m m'
  symbols : m'.symbols = m.symbols
  queue : ∀ r ∈ q, r ∈ q'
  /-- Only these files have more marked. -/
  adds : ∀ i, Present m' i → Present m i ∨ files i

omit [Calls σ] in
theorem Grown.trans {objs res q1 q2 q3} {m1 m2 m3 : Marks} {files files' : Std.Usize → Prop} (h : Grown objs res q1 q2 m1 m2 files)
    (h' : Grown objs res q2 q3 m2 m3 files') (same : ∀ i, files' i → files i) : Grown objs res q1 q3 m1 m3 files :=
  ⟨h'.inv, h.le.trans h'.le, h'.symbols.trans h.symbols, fun r m => h'.queue r (h.queue r m), fun i p => (h'.adds i p).elim (h.adds i) fun f => .inr (same i f)⟩

variable {objects : Slice Object} {res : Ref → Ref} {find : Str → Option Ref} {T K : Type} {inst : core.ops.function.Fn T Str (Option Ref)} {kept : T}
  {tells : core.ops.function.Fn K Str Bool} {describes : K}

theorem whole_exact {o : Object} {oi : Std.Usize} {q q' : Queue} {m m' : Marks} (at_ : objects.val[oi.val]? = some o) (inv : Inv objects.val res q.val m)
    (run : roots.whole tells q m o oi describes = ok (.Ok (), q', m')) :
    Grown objects.val res q.val q'.val m m' (· = oi) ∧ Whole o oi m' := by
  unfold roots.whole at run
  obtain ⟨⟨q1, c1⟩, h1, run⟩ := bound run
  obtain ⟨t1, h2, run⟩ := bound run
  obtain ⟨⟨r1, q2, g1⟩, h3, run⟩ := bound run
  obtain ⟨cf, hc, run⟩ := bound run
  cases r1 with
  | Err e =>
    cases ok_inj hc
    obtain ⟨r2, h, run⟩ := bound run
    have := ok_inj run
    simp only [Prod.mk.injEq] at this
    exact (residual_err h _ this.1).elim
  | Ok u =>
    cases ok_inj hc
    obtain ⟨q3, h4, run⟩ := bound run
    obtain ⟨⟨q4, d1⟩, h5, run⟩ := bound run
    cases ok_inj run
    obtain ⟨code, allCode⟩ := whole_code_ok inv.sound.code h1
    obtain ⟨tags, allTags⟩ := whole_tags_ok h2
    obtain ⟨more, globals, allGlobals⟩ := whole_globals_ok h3
    have customs := whole_customs_ok h4
    obtain ⟨data, allData⟩ := whole_data_ok inv.sound.data h5
    have rest : ∀ r ∈ q1.val, r ∈ q'.val := fun r h => data.queue r (customs r (more r h))
    have le : Le m { m with code := c1, data := d1, globals := g1, tags := t1 } := ⟨fun _ h => h, code.marks, data.marks, fun r => (globals r).1, fun r => (tags r).1⟩
    have up : ∀ r, Covered res q.val m r → Covered res q'.val { m with code := c1, data := d1, globals := g1, tags := t1 } r :=
      fun r c => c.imp (fun h => rest r (code.queue r h)) id
    refine ⟨⟨⟨⟨inv.sound.symbols, code.good, data.good⟩, fun r o' s hr ho hs own => Defined.le le (inv.defined r o' s hr ho hs own),
      fun r o' c hr ho hc n mem => ?_, fun r o' c hr ho hc n mem => ?_⟩, le, rfl, fun r h => rest r (code.queue r h), fun i h => ?_⟩, allCode, allData, allGlobals, allTags⟩
    · rcases code.new r hr with hr | ⟨e, c', hc', all⟩
      · exact up _ (inv.code r o' c hr ho hc n mem)
      · rw [e] at ho
        cases Option.some.inj (ho.symm.trans at_)
        cases Option.some.inj (hc'.symm.trans hc)
        exact .inl (rest _ (e ▸ all n mem))
    · rcases data.new r hr with hr | ⟨e, c', hc', all⟩
      · exact up _ (inv.data r o' c hr ho hc n mem)
      · rw [e] at ho
        cases Option.some.inj (ho.symm.trans at_)
        cases Option.some.inj (hc'.symm.trans hc)
        exact .inl (e ▸ all n mem)
    · obtain ⟨r, rfl, h | h | h | h⟩ := h
      · exact (code.new r h).imp (fun h => ⟨r, rfl, .inl h⟩) And.left
      · exact (data.new r h).imp (fun h => ⟨r, rfl, .inr (.inl h)⟩) And.left
      · exact ((globals r).2 h).imp (fun h => ⟨r, rfl, .inr (.inr (.inl h))⟩) id
      · exact ((tags r).2 h).imp (fun h => ⟨r, rfl, .inr (.inr (.inr h))⟩) id

/-- A file with nothing to keep has no constructors, and all its roots. -/
theorem rooted_ok {o : Object} {oi : Std.Usize} (run : roots.rooted o = ok false) : o.constructors.val = [] ∧ ∀ p d, Rooted o oi find p d := by
  unfold roots.rooted at run
  obtain ⟨b, h1, run⟩ := bound run
  split at run
  swap
  · cases ok_inj run
  next empty =>
  have empty : o.constructors.val = [] := by
    subst empty; simpa [alloc.vec.Vec.is_empty] using h1
  obtain ⟨it, h2, run⟩ := bound run
  obtain ⟨o1, h3, run⟩ := bound run
  have retained : o1 ≠ some false ∧ (o1 = none → ∀ c ∈ o.data.val, c.retain = false) := by
    cases ok_inj h2
    unfold roots.rooted_loop0 at h3
    refine PartialLoop.returns (fun x : core.slice.iter.Iter Chunk => x.slice.val = o.data.val ∧ ∀ j c, j < x.i → o.data.val[j]? = some c → c.retain = false)
      (fun y => y ≠ some false ∧ (y = none → ∀ c ∈ o.data.val, c.retain = false)) ?_ ⟨by simp [alloc.vec.Vec.deref], fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩ h3
    rintro it x ⟨same, past⟩ step
    unfold roots.rooted_loop0.body at step
    obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
    obtain ⟨at_, next⟩ := next_slice hn
    rw [same] at at_
    cases o4 with
    | none =>
      cases ok_inj step
      refine ⟨nofun, fun _ c mem => ?_⟩
      obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
      exact past j c (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 (List.getElem?_eq_none_iff.mp at_)) hj
    | some c =>
      cases next (by simp)
      simp only [uncurry] at step
      split at step
      · cases ok_inj step; exact ⟨by simp, nofun⟩
      next no =>
        cases ok_inj step
        refine ⟨same, fun j c' lt hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
        · exact past j c' lt hj
        · cases Option.some.inj (hj.symm.trans at_); simpa using no
  cases o1 with
  | some b1 => cases ok_inj run; exact (retained.1 rfl).elim
  | none =>
  obtain ⟨it2, h4, run⟩ := bound run
  obtain ⟨o2, h5, run⟩ := bound run
  have used : o2 ≠ some false ∧ (o2 = none → ∀ s ∈ o.symbols.val, ¬Used o s) := by
    cases ok_inj h4
    unfold roots.rooted_loop1 at h5
    refine PartialLoop.returns (fun x : core.slice.iter.Iter Symbol => x.slice.val = o.symbols.val ∧ ∀ j c, j < x.i → o.symbols.val[j]? = some c → ¬Used o c)
      (fun y => y ≠ some false ∧ (y = none → ∀ c ∈ o.symbols.val, ¬Used o c)) ?_ ⟨by simp [alloc.vec.Vec.deref], fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩ h5
    rintro it x ⟨same, past⟩ step
    unfold roots.rooted_loop1.body at step
    obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
    obtain ⟨at_, next⟩ := next_slice hn
    rw [same] at at_
    cases o4 with
    | none =>
      cases ok_inj step
      refine ⟨nofun, fun _ c mem => ?_⟩
      obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
      exact past j c (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 (List.getElem?_eq_none_iff.mp at_)) hj
    | some c =>
      cases next (by simp)
      simp only [uncurry] at step
      obtain ⟨b, hb, step⟩ := bound step
      have hb := local_no_strip_ok (o := o) hb
      split at step
      · cases ok_inj step; exact ⟨by simp, nofun⟩
      next no =>
        cases ok_inj step
        refine ⟨same, fun j c' lt hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
        · exact past j c' lt hj
        · cases Option.some.inj (hj.symm.trans at_); exact fun u => no (hb.mpr u)
  cases o2 with
  | some b1 => cases ok_inj run; exact (used.1 rfl).elim
  | none =>
  exact ⟨empty, fun p d => {
    constructors := fun c mem => by rw [empty] at mem; cases mem
    used := fun si s hs u _ => (used.2 rfl s (List.mem_of_getElem? hs) u).elim
    retained := fun di c hc on _ => by rw [retained.2 rfl c (List.mem_of_getElem? hc)] at on; cases on }⟩

/-- What files before number `n` keep is queued or marked. A member of an archive waits under `--gc-sections`, unless it has nothing to keep. -/
def Kept (objs : List Object) (find : Str → Option Ref) (active : List Bool) (gc : Bool) (q : List Ref) (m : Marks) (pending : List Std.Usize) (n : Nat) : Prop :=
  ∀ (i : Std.Usize) o, i.val < n → active[i.val]? = some true → objs[i.val]? = some o →
    if gc = true ∧ o.lazy = true then i ∈ pending ∨ o.constructors.val = [] ∧ ∀ p d, Rooted o i find p d
    else Rooted o i find (· ∈ q) m.data ∧ (gc = false → Whole o i m)

omit [Foreign σ] [Calls σ] in
theorem All.mono {dropped : α → Bool} {rows : List α} {oi : Std.Usize} {p p' : Ref → Prop} {n : Nat} (h : All dropped rows oi p n) (up : ∀ r, p r → p' r) :
    All dropped rows oi p' n := fun i c lt hc on => up _ (h i c lt hc on)

omit [Calls σ] in
theorem Whole.mono {o : Object} {oi : Std.Usize} {m m' : Marks} (h : Whole o oi m) (le : Le m m') : Whole o oi m' :=
  ⟨h.code.mono le.code, h.data.mono le.data, h.globals.mono le.globals, h.tags.mono le.tags⟩

theorem Kept.next {objs find active gc} {q q' : List Ref} {m m' : Marks} {pending pending' : List Std.Usize} {n : Nat} {i : Std.Usize}
    (h : Kept objs find active gc q m pending n) (queue : ∀ r ∈ q, r ∈ q') (le : Le m m') (waits : ∀ j ∈ pending, j ∈ pending') (count : i.val = n)
    (now : ∀ o, active[i.val]? = some true → objs[i.val]? = some o →
      if gc = true ∧ o.lazy = true then i ∈ pending' ∨ o.constructors.val = [] ∧ ∀ p d, Rooted o i find p d
      else Rooted o i find (· ∈ q') m'.data ∧ (gc = false → Whole o i m')) : Kept objs find active gc q' m' pending' (n+1) := by
  intro j o lt on ho
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | e
  · have := h j o lt on ho
    by_cases lazy : gc = true ∧ o.lazy = true
    · rw [ite_eq_left lazy] at this ⊢
      exact this.imp (waits j) id
    · rw [ite_eq_right lazy] at this ⊢
      exact ⟨this.1.mono queue le.data, fun e => (this.2 e).mono le⟩
  · have : j = i := UScalar.eq_of_val_eq (by rw [e, count])
    subst this
    exact now o on ho

/-- A file that is there from the start: any that doesn't wait. -/
def First (objs : List Object) (active : List Bool) (gc : Bool) (i : Std.Usize) : Prop :=
  active[i.val]? = some true ∧ ∀ o, objs[i.val]? = some o → ¬(gc = true ∧ o.lazy = true)

/-- **What the files keep** before the walk. -/
theorem files_exact (numbered : ∀ o ∈ objects.val, Numbered o) (finds : ∀ n r, inst.call kept n = ok r → r = find n) {q q' : Queue} {m m' : Marks}
    {gc : Bool} {active : Slice Bool} {pending : alloc.vec.Vec Std.Usize} (inv : Inv objects.val res q.val m)
    (run : roots.files inst tells q m gc objects active kept describes = ok (.Ok pending, q', m')) :
    Grown objects.val res q.val q'.val m m' (First objects.val active.val gc) ∧ Kept objects.val find active.val gc q'.val m' pending.val active.val.length := by
  unfold roots.files at run
  obtain ⟨i, h1, run⟩ := bound run
  obtain ⟨it, h2, run⟩ := bound run
  cases ok_inj h1
  cases ok_inj h2
  unfold roots.files_loop at run
  refine PartialLoop.returns (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Bool) × Queue × Marks × alloc.vec.Vec Std.Usize =>
      x.1.iter.slice.val = active.val ∧ x.1.count.val = x.1.iter.i ∧ Grown objects.val res q.val x.2.1.val m x.2.2.1 (First objects.val active.val gc) ∧
      Kept objects.val find active.val gc x.2.1.val x.2.2.1 x.2.2.2.val x.1.iter.i)
    (fun y : core.result.Result (alloc.vec.Vec Std.Usize) anyhow.Error × Queue × Marks => ∀ pending, y.1 = .Ok pending →
      Grown objects.val res q.val y.2.1.val m y.2.2 (First objects.val active.val gc) ∧ Kept objects.val find active.val gc y.2.1.val y.2.2 pending.val active.val.length) ?_
    ⟨rfl, rfl, ⟨inv, .refl _, rfl, fun _ h => h, fun _ h => .inl h⟩, fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩ run _ rfl
  rintro ⟨it, q1, m1, w1⟩ x ⟨same, count, grown, past⟩ step
  dsimp only at same count grown past step
  unfold roots.files_loop.body at step
  obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
  rcases next_counted count hn with ⟨rfl, out⟩ | ⟨c, rfl, at_, next, count1⟩
  · cases ok_inj step
    rw [same] at out
    rintro _ ⟨⟩
    exact ⟨grown, fun i o lt => past i o (Nat.lt_of_lt_of_le lt out)⟩
  rw [same] at at_
  simp only [uncurry] at step
  have finish : ∀ (q2 : Queue) (m2 : Marks) (w2 : alloc.vec.Vec Std.Usize), Grown objects.val res q1.val q2.val m1 m2 (First objects.val active.val gc) → (∀ j ∈ w1.val, j ∈ w2.val) →
      (∀ o, active.val[it.count.val]? = some true → objects.val[it.count.val]? = some o →
        if gc = true ∧ o.lazy = true then it.count ∈ w2.val ∨ o.constructors.val = [] ∧ ∀ p d, Rooted o it.count find p d
        else Rooted o it.count find (· ∈ q2.val) m2.data ∧ (gc = false → Whole o it.count m2)) →
      it1.iter.slice.val = active.val ∧ it1.count.val = it1.iter.i ∧ Grown objects.val res q.val q2.val m m2 (First objects.val active.val gc) ∧
        Kept objects.val find active.val gc q2.val m2 w2.val it1.iter.i := by
    intro q2 m2 w2 more waits now
    refine ⟨by rw [next]; exact same, by rw [count1, next], grown.trans more fun _ h => h, ?_⟩
    rw [next]
    exact past.next more.queue more.le waits count now
  have still : Grown objects.val res q1.val q1.val m1 m1 (First objects.val active.val gc) := ⟨grown.inv, .refl _, rfl, fun _ h => h, fun _ h => .inl h⟩
  split at step
  swap
  next off =>
    cases ok_inj step
    refine finish _ _ _ still (fun _ h => h) fun o on => ?_
    rw [count, at_] at on
    exact (off (Option.some.inj on)).elim
  obtain ⟨o1, ho, step⟩ := bound step
  have ho := index_ok ho
  have unique : ∀ {o}, objects.val[it.count.val]? = some o → o = o1 := fun h => Option.some.inj (h.symm.trans ho)
  have rooted : ∀ {q2 : Queue} {d2 : Reachable}, reach.root_file (core.ops.function.FnShared inst) q1 m1.data o1 it.count kept = ok (q2, d2) →
      Grown objects.val res q1.val q2.val m1 { m1 with data := d2 } (· = it.count) ∧ Rooted o1 it.count find (· ∈ q2.val) d2 := by
    intro q2 d2 hr
    obtain ⟨seeded, rooted⟩ := root_file_exact (fun n r h => finds n r h) (numbered _ (List.mem_of_getElem? ho)) grown.inv.sound.data hr
    obtain ⟨inv2, le, _⟩ := seeded.inv ho grown.inv
    refine ⟨⟨inv2, le, rfl, seeded.queue, fun i h => ?_⟩, rooted⟩
    obtain ⟨r, rfl, h | h | h⟩ := h
    · exact .inl ⟨r, rfl, .inl h⟩
    · exact (seeded.new r h).imp (fun h => ⟨r, rfl, .inr (.inl h)⟩) And.left
    · exact .inl ⟨r, rfl, .inr (.inr h)⟩
  have counts : ¬(gc = true ∧ o1.lazy = true) → ∀ i, i = it.count → First objects.val active.val gc i := by
    rintro here i rfl
    exact ⟨by rw [count, at_]; congr, fun o ho' => by cases unique ho'; exact here⟩
  cases gc with
  | true =>
    simp only [ite_true] at step
    split at step
    next lazy =>
      obtain ⟨b, hb, step⟩ := bound step
      cases b with
      | true =>
        simp only [ite_true] at step
        obtain ⟨w2, hw, step⟩ := bound step
        cases ok_inj step
        have hw := push_ok hw
        refine finish _ _ _ still (fun j h => by rw [hw]; exact List.mem_append_left _ h) fun o _ ho' => ?_
        cases unique ho'
        rw [ite_eq_left ⟨rfl, lazy⟩, hw]
        exact .inl (by simp)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at step
        cases ok_inj step
        refine finish _ _ _ still (fun _ h => h) fun o _ ho' => ?_
        cases unique ho'
        rw [ite_eq_left ⟨rfl, lazy⟩]
        exact .inr (rooted_ok hb)
    next eager =>
      obtain ⟨⟨q2, d2⟩, hr, step⟩ := bound step
      cases ok_inj step
      obtain ⟨more, roots⟩ := rooted hr
      refine finish _ _ _ { more with adds := fun i h => (more.adds i h).imp id (counts (fun h => eager h.2) i) } (fun _ h => h) fun o _ ho' => ?_
      cases unique ho'
      rw [ite_eq_right fun h => eager h.2]
      exact ⟨roots, nofun⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at step
    obtain ⟨⟨q2, d2⟩, hr, step⟩ := bound step
    obtain ⟨⟨r1, q3, m3⟩, hw, step⟩ := bound step
    obtain ⟨cf, hc, step⟩ := bound step
    obtain ⟨more, roots⟩ := rooted hr
    cases r1 with
    | Err e =>
      cases ok_inj hc
      obtain ⟨r2, h, step⟩ := bound step
      cases ok_inj step
      exact fun w e => (residual_err h w e).elim
    | Ok u =>
      cases ok_inj hc
      cases ok_inj step
      obtain ⟨most, whole⟩ := whole_exact ho more.inv hw
      have both := more.trans most fun _ h => h
      refine finish _ _ _ { both with adds := fun i h => (both.adds i h).imp id (counts nofun i) } (fun _ h => h) fun o _ ho' => ?_
      cases unique ho'
      rw [ite_eq_right nofun]
      exact ⟨roots.mono most.queue most.le.data, fun _ => whole⟩

#print axioms files_exact
end WasmReach
