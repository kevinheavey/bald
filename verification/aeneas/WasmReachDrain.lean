import WasmReachStep

/-! The worklist. Whatever the queue leads to is marked when it is empty, with the definitions of all marked symbols and the symbols
that marked functions and segments reference. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReach
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The symbol that stands for `r` is marked, or will be. -/
def Covered (res : Ref → Ref) (q : List Ref) (m : Marks) (r : Ref) : Prop := r ∈ q ∨ held m.symbols (res r)

/-- **What holds between two steps of the walk.** With an empty queue, the marks are closed. -/
structure Inv (objs : List Object) (res : Ref → Ref) (q : List Ref) (m : Marks) : Prop where
  sound : Sound m
  defined : ∀ r o s, held m.symbols r → objs[r.1.val]? = some o → o.symbols.val[r.2.val]? = some s → ¬Undefined s → Defined m o r.1 s
  code : ∀ r o c, held m.code r → objs[r.1.val]? = some o → o.code.val[r.2.val]? = some c →
    ∀ n ∈ named (relocsOf o c), Covered res q m (r.1, n)
  data : ∀ r o c, held m.data r → objs[r.1.val]? = some o → o.data.val[r.2.val]? = some c →
    ∀ n ∈ named (relocsOf o c), Covered res q m (r.1, n)

/-- Whether an archive member has a live definition. -/
def Touched (objs : List Object) (m : Marks) (i : Std.Usize) : Prop :=
  ∃ r o s, r.1 = i ∧ held m.symbols r ∧ objs[r.1.val]? = some o ∧ o.symbols.val[r.2.val]? = some s ∧ ¬Undefined s

/-- A member that waits has no live definition. -/
def Waits (objs : List Object) (m : Marks) (w : alloc.vec.Vec Bool) : Prop :=
  ∀ i : Std.Usize, w.val[i.val]? = some true → ¬Touched objs m i

/-- Something of file `i` is marked, besides symbols. -/
def Present (m : Marks) (i : Std.Usize) : Prop :=
  ∃ r : Ref, r.1 = i ∧ (held m.code r ∨ held m.data r ∨ Marked.has m.globals r ∨ Marked.has m.tags r)

/-- A file with something marked has a live definition, or was there from the start. -/
def Home (objs : List Object) (first : Std.Usize → Prop) (m : Marks) : Prop := ∀ i, Present m i → first i ∨ Touched objs m i

/-- What a round of the worklist does to the members: some that waited are reached. -/
structure Moves (a b : reach.Members) : Prop where
  promoted : b.promoted = a.promoted
  reached : ∀ i ∈ a.reached.val, i ∈ b.reached.val
  waiting : ∀ i : Std.Usize, a.waiting.val[i.val]? = some true → b.waiting.val[i.val]? = some true ∨ i ∈ b.reached.val

theorem Moves.trans {a b c : reach.Members} (h : Moves a b) (h' : Moves b c) : Moves a c where
  promoted := h'.promoted.trans h.promoted
  reached i mem := h'.reached i (h.reached i mem)
  waiting i w := (h.waiting i w).elim (h'.waiting i) fun mem => .inr (h'.reached i mem)

omit [Calls σ] in
theorem Touched.mono {objs : List Object} {m m' : Marks} {i : Std.Usize} (h : Touched objs m i) (le : ∀ r, held m.symbols r → held m'.symbols r) :
    Touched objs m' i := by
  obtain ⟨r, o, s, e, h, rest⟩ := h
  exact ⟨r, o, s, e, le r h, rest⟩

theorem Le.trans {a b c : Marks} (h : Le a b) (h' : Le b c) : Le a c :=
  ⟨fun r x => h'.symbols r (h.symbols r x), fun r x => h'.code r (h.code r x), fun r x => h'.data r (h.data r x),
    fun r x => h'.globals r (h.globals r x), fun r x => h'.tags r (h.tags r x)⟩

omit [Foreign σ] [Calls σ] in
theorem pop_ok {v w : Queue} {o} (h : alloc.vec.Vec.pop v = ok (o, w)) :
    (o = none ∧ v.val = [] ∧ w.val = []) ∨ ∃ r, o = some r ∧ v.val = w.val ++ [r] := by
  obtain ⟨_, run, one, two⟩ := Straight.result (alloc.vec.Vec.pop_spec v)
  cases ok_inj (h.symm.trans run)
  dsimp only at one two
  cases last : v.val.getLast? with
  | none =>
    have := List.getLast?_eq_none_iff.mp last
    exact .inl ⟨one.trans last, this, by rw [two, this]; rfl⟩
  | some r => exact .inr ⟨r, one.trans last, by rw [two]; exact (List.dropLast_append_getLast? r last).symm⟩

/-- What a round leaves. -/
structure Round (objs : List Object) (res : Ref → Ref) (q q' : List Ref) (m m' : Marks) (a b : reach.Members) : Prop where
  inv : Inv objs res q' m'
  le : Le m m'
  covers : ∀ r, Covered res q m r → Covered res q' m' r
  waits : Waits objs m' b.waiting
  moves : Moves a b
  home : ∀ first, Home objs first m → Home objs first m'
  live : ∀ i ∈ b.reached.val, i ∈ a.reached.val ∨ Touched objs m' i

/-- What one turn of the loop leaves, or its end. -/
def Next (objs : List Object) (res : Ref → Ref) (q : List Ref) (m : Marks) (a : reach.Members) :
    ControlFlow (Queue × Marks × reach.Members) (core.result.Result Unit anyhow.Error × Queue × Marks × reach.Members) → Prop
  | .cont y => Round objs res q y.1.val m y.2.1 a y.2.2
  | .done y => y.1 = .Ok () → y.2.1.val = [] ∧ Round objs res q y.2.1.val m y.2.2.1 a y.2.2.2

variable {objects : Slice Object} {res : Ref → Ref} {T : Type} {inst : core.ops.function.Fn T Ref Ref} {resolve : T}

theorem drain_step (numbered : ∀ o ∈ objects.val, Numbered o) (resolves : ∀ r r', inst.call resolve r = ok r' → r' = res r)
    {q : Queue} {m : Marks} {a : reach.Members} (inv : Inv objects.val res q.val m) (waits : Waits objects.val m a.waiting) {x}
    (step : reach.drain_loop.body inst objects resolve q m a = ok x) : Next objects.val res q.val m a x := by
  unfold reach.drain_loop.body at step
  obtain ⟨⟨o, q1⟩, hq, step⟩ := bound step
  rcases pop_ok hq with ⟨rfl, e, e'⟩ | ⟨r, rfl, e⟩
  · cases ok_inj step
    exact fun _ => ⟨e', by rw [e, e']; exact ⟨e ▸ inv, .refl _, fun _ h => h, waits, ⟨rfl, fun _ h => h, fun _ h => .inl h⟩, fun _ h => h, fun _ h => .inl h⟩⟩
  simp only [uncurry] at step
  obtain ⟨r1, hr, step⟩ := bound step
  cases resolves _ _ hr
  obtain ⟨⟨b, marked⟩, hb, step⟩ := bound step
  obtain ⟨good, exact_, old⟩ := insert_exact inv.sound.symbols hb
  -- With the symbol marked, the queue can do without it.
  have cover : ∀ r1, Covered res q.val m r1 → Covered res q1.val { m with symbols := marked } r1 := by
    rintro r1 (mem | h)
    · rw [e, List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact .inl mem
      · exact .inr ((exact_ _).mpr (.inl rfl))
    · exact .inr ((exact_ _).mpr (.inr h))
  have le : Le m { m with symbols := marked } := { Le.refl m with symbols := fun r h => (exact_ r).mpr (.inr h) }
  -- Every other marked symbol keeps its definition.
  have others : ∀ r2 o s, r2 ≠ res r → held marked r2 → objects.val[r2.1.val]? = some o → o.symbols.val[r2.2.val]? = some s → ¬Undefined s →
      Defined m o r2.1 s := fun r2 o s ne h => inv.defined r2 o s (((exact_ _).mp h).resolve_left ne)
  have settled : (∀ o s, objects.val[(res r).1.val]? = some o → o.symbols.val[(res r).2.val]? = some s → ¬Undefined s → Defined m o (res r).1 s) →
      (∀ i, a.waiting.val[i.val]? = some true → i = (res r).1 → ∀ o s, objects.val[i.val]? = some o → o.symbols.val[(res r).2.val]? = some s →
        Undefined s) → Round objects.val res q.val q1.val m { m with symbols := marked } a a := by
    intro now quiet
    refine ⟨⟨⟨good, inv.sound.code, inv.sound.data⟩, fun r2 o s h ho hs own => ?_, fun r2 o c h ho hc n mem => ?_, fun r2 o c h ho hc n mem => ?_⟩,
      le, cover, fun i w => ?_, ⟨rfl, fun _ h => h, fun _ h => .inl h⟩, fun _ home i h => (home i h).imp id fun t => t.mono le.symbols, fun _ h => .inl h⟩
    · refine Defined.le le ?_
      by_cases same : r2 = res r
      · subst same; exact now o s ho hs own
      · exact others r2 o s same h ho hs own
    · exact cover _ (inv.code r2 o c h ho hc n mem)
    · exact cover _ (inv.data r2 o c h ho hc n mem)
    · rintro ⟨r2, o, s, rfl, h, ho, hs, own⟩
      rcases (exact_ _).mp h with rfl | h
      · exact own (quiet _ w rfl o s ho hs)
      · exact waits _ w ⟨r2, o, s, rfl, h, ho, hs, own⟩
  simp only [uncurry] at step
  split at step
  swap
  next known =>
    cases ok_inj step
    have known := old (by simpa using known)
    refine settled (fun o s ho hs own => inv.defined _ o s known ho hs own) fun i w e o s ho hs => ?_
    subst e
    by_contra own
    exact waits _ w ⟨_, o, s, rfl, known, ho, hs, own⟩
  obtain ⟨o1, ho, step⟩ := bound step
  have ho := index_ok ho
  obtain ⟨s, hs, step⟩ := bound step
  have hs := vec_ok hs
  obtain ⟨b1, hu, step⟩ := bound step
  split at step
  next u =>
    cases ok_inj step
    have u := (undefined_ok hu).mp u
    refine settled (fun o s' ho' hs' own => ?_) fun i w e o s' ho' hs' => ?_
    · cases Option.some.inj (ho'.symm.trans ho)
      cases Option.some.inj (hs'.symm.trans hs)
      exact (own u).elim
    · subst e
      cases Option.some.inj (ho'.symm.trans ho)
      cases Option.some.inj (hs'.symm.trans hs)
      exact u
  next u =>
  have own := mt (undefined_ok hu).mpr u
  obtain ⟨o2, hw, step⟩ := bound step
  obtain ⟨o3, hc, step⟩ := bound step
  obtain ⟨⟨q2, r3, v, v1⟩, hm, last⟩ := bound step
  have found : o3 = a.waiting.val[(res r).1.val]? := by
    have hw : ok (a.waiting.val[(res r).1.val]?) = ok o2 := by simpa [core.slice.Slice.get, alloc.vec.Vec.deref] using hw
    rw [← ok_inj hw] at hc
    cases e : a.waiting.val[(res r).1.val]? <;> simp [e, core.option.Option.copied] at hc <;> exact hc.symm
  -- A member that waited for this is reached.
  obtain ⟨rfl, rfl, reached, waiting, still, added⟩ : q2 = q1 ∧ r3 = marked ∧ (∀ i ∈ a.reached.val, i ∈ v1.val) ∧
      (∀ i : Std.Usize, a.waiting.val[i.val]? = some true → v.val[i.val]? = some true ∨ i ∈ v1.val) ∧
      (∀ i : Std.Usize, v.val[i.val]? = some true → a.waiting.val[i.val]? = some true ∧ i ≠ (res r).1) ∧ ∀ i ∈ v1.val, i ∈ a.reached.val ∨ i = (res r).1 := by
    cases o3 with
    | none =>
      cases ok_inj hm
      exact ⟨rfl, rfl, fun _ h => h, fun _ h => .inl h, fun i h => ⟨h, by rintro rfl; rw [← found] at h; cases h⟩, fun _ h => .inl h⟩
    | some b2 =>
      obtain ⟨⟨v2, v3⟩, h1, h2⟩ := bound hm
      cases ok_inj h2
      split at h1
      next yes =>
        obtain ⟨⟨_, back⟩, h3, h1⟩ := bound h1
        obtain ⟨v4, h4, h1⟩ := bound h1
        cases ok_inj h1
        obtain ⟨_, put⟩ := vec_set h3
        have h4 := push_ok h4
        refine ⟨rfl, rfl, fun i h => by rw [h4]; exact List.mem_append_left _ h, fun i h => ?_, fun i h => ?_,
          fun i h => by rw [h4, List.mem_append, List.mem_singleton] at h; exact h⟩
        · by_cases same : i = (res r).1
          · subst same; exact .inr (by rw [h4]; simp)
          · refine .inl ?_
            rw [put, List.getElem?_set, ite_eq_right fun e => same (UScalar.eq_of_val_eq e.symm)]
            exact h
        · rw [put, List.getElem?_set] at h
          split at h
          · split at h <;> cases h
          next ne => exact ⟨h, fun e => ne (by rw [e])⟩
      next no =>
        cases ok_inj h1
        refine ⟨rfl, rfl, fun _ h => h, fun _ h => .inl h, fun i h => ⟨h, ?_⟩, fun _ h => .inl h⟩
        rintro rfl
        rw [← found] at h
        exact no (Option.some.inj h)
  simp only [uncurry] at last
  obtain ⟨⟨r4, q3, m1⟩, he, step⟩ := bound last
  obtain ⟨cf, hcf, step⟩ := bound step
  cases r4 with
  | Err err =>
    cases ok_inj hcf
    obtain ⟨r5, h5, step⟩ := bound step
    cases ok_inj step
    exact fun e => (residual_err h5 _ e).elim
  | Ok nothing =>
    cases nothing
    cases ok_inj hcf
    cases ok_inj step
    have done := expand_exact (q := q2) (q' := q3) (m := { m with symbols := r3 }) (m' := m1) ⟨good, inv.sound.code, inv.sound.data⟩ (numbered _ (List.mem_of_getElem? ho)) hs own he
    have up : ∀ r1, Covered res q2.val { m with symbols := r3 } r1 → Covered res q3.val m1 r1 := by
      rintro r1 (mem | h)
      · exact .inl (done.queue _ mem)
      · exact .inr (by rw [done.symbols]; exact h)
    have here : Touched objects.val m1 (res r).1 :=
      ⟨res r, _, s, rfl, by rw [done.symbols]; exact (exact_ _).mpr (.inl rfl), ho, hs, own⟩
    refine ⟨⟨done.sound, fun r2 o s' h ho' hs' own' => ?_, fun r2 o c h ho' hc n mem => ?_, fun r2 o c h ho' hc n mem => ?_⟩, le.trans done.le,
      fun r1 h => up _ (cover _ h), fun i w => ?_, ⟨rfl, reached, waiting⟩, fun first home i h => ?_,
      fun i h => (added i h).imp id fun e => by rw [e]; exact here⟩
    · rw [done.symbols] at h
      by_cases same : r2 = res r
      · subst same
        cases Option.some.inj (ho'.symm.trans ho)
        cases Option.some.inj (hs'.symm.trans hs)
        exact done.defined
      · exact Defined.le (le.trans done.le) (others r2 o s' same h ho' hs' own')
    · rcases done.code r2 h with h | ⟨e, c', hc', all⟩
      · exact up _ (cover _ (inv.code r2 o c h ho' hc n mem))
      · rw [e] at ho'
        cases Option.some.inj (ho'.symm.trans ho)
        cases Option.some.inj (hc'.symm.trans hc)
        exact .inl (e ▸ all n mem)
    · rcases done.data r2 h with h | ⟨e, c', hc', all⟩
      · exact up _ (cover _ (inv.data r2 o c h ho' hc n mem))
      · rw [e] at ho'
        cases Option.some.inj (ho'.symm.trans ho)
        cases Option.some.inj (hc'.symm.trans hc)
        exact .inl (e ▸ all n mem)
    · obtain ⟨w, ne⟩ := still i w
      rintro ⟨r2, o, s', rfl, h, ho', hs', own'⟩
      rw [done.symbols] at h
      rcases (exact_ _).mp h with rfl | h
      · exact ne rfl
      · exact waits _ w ⟨r2, o, s', rfl, h, ho', hs', own'⟩
    · obtain ⟨r2, rfl, h⟩ := h
      have old : ∀ {p : Prop}, (p → Present m r2.1) → p ∨ r2.1 = (res r).1 → first r2.1 ∨ Touched objects.val m1 r2.1 := by
        rintro p there (h | e)
        · exact (home _ (there h)).imp id fun t => t.mono (le.trans done.le).symbols
        · exact .inr (e ▸ here)
      rcases h with h | h | h | h
      · exact old (fun h => ⟨r2, rfl, .inl h⟩) ((done.code r2 h).imp id And.left)
      · exact old (fun h => ⟨r2, rfl, .inr (.inl h)⟩) ((done.data r2 h).imp id And.left)
      · exact old (fun h => ⟨r2, rfl, .inr (.inr (.inl h))⟩) (done.globals r2 h)
      · exact old (fun h => ⟨r2, rfl, .inr (.inr (.inr h))⟩) (done.tags r2 h)

/-- **The queue runs empty, and all that it leads to is marked.** -/
theorem drain_exact (numbered : ∀ o ∈ objects.val, Numbered o) (resolves : ∀ r r', inst.call resolve r = ok r' → r' = res r)
    {q q' : Queue} {m m' : Marks} {a b : reach.Members} (inv : Inv objects.val res q.val m) (waits : Waits objects.val m a.waiting)
    (run : reach.drain inst q m a objects resolve = ok (.Ok (), q', m', b)) :
    q'.val = [] ∧ Round objects.val res q.val q'.val m m' a b := by
  unfold reach.drain reach.drain_loop at run
  refine PartialLoop.returns (fun x : Queue × Marks × reach.Members => Round objects.val res q.val x.1.val m x.2.1 a x.2.2)
    (fun y => y.1 = .Ok () → y.2.1.val = [] ∧ Round objects.val res q.val y.2.1.val m y.2.2.1 a y.2.2.2) ?_
    ⟨inv, .refl _, fun _ h => h, waits, ⟨rfl, fun _ h => h, fun _ h => .inl h⟩, fun _ h => h, fun _ h => .inl h⟩ run rfl
  rintro ⟨q1, m1, a1⟩ x here step
  have next := drain_step numbered resolves here.inv here.waits step
  have join : ∀ {q2 m2 a2}, Round objects.val res q1.val q2 m1 m2 a1 a2 → Round objects.val res q.val q2 m m2 a a2 := fun r =>
    ⟨r.inv, here.le.trans r.le, fun x h => r.covers x (here.covers x h), r.waits, here.moves.trans r.moves, fun first h => r.home first (here.home first h),
      fun i h => (r.live i h).elim (fun h => (here.live i h).imp id fun t => t.mono r.le.symbols) .inr⟩
  cases x with
  | cont y => exact join next
  | done y => exact fun e => ⟨(next e).1, join (next e).2⟩

#print axioms drain_exact


end WasmReach
