import WasmReachFiles

/-! The symbols that are kept for their flags or for options. Each definition that is asked for is queued, and listed for export. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReach
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

variable {N : Type} {inst : roots.Names N} {names : N} {policy : roots.Policy} {objects : Slice Object} {res : Ref → Ref} {orig : Ref → Option Ref}

/-- What Bald's answers about names are. -/
structure Answers (inst : roots.Names N) (names : N) (res : Ref → Ref) (orig : Ref → Option Ref) : Prop where
  resolve : ∀ r r', inst.resolve names r = ok r' → r' = res r
  original : ∀ r o, inst.original names r = ok o → o = orig r

/-- The definition that a symbol leads to when it is a root. -/
def lead (res : Ref → Ref) (orig : Ref → Option Ref) (r : Ref) : Ref := (orig r).getD (res r)

/-- Whether a flag or an option asks for the definition `s`. -/
def Asked (objs : List Object) (res : Ref → Ref) (orig : Ref → Option Ref) (policy : roots.Policy) (r : Ref) (s : Symbol) : Prop :=
  policy.export_all = true ∨ s.flags.val &&& 0x20 ≠ 0 ∧ ((orig r).isSome = true ∨ res r = r) ∨
    policy.export_dynamic = true ∧ ∀ o t, objs[(lead res orig r).1.val]? = some o → o.symbols.val[(lead res orig r).2.val]? = some t → t.flags.val &&& 4 = 0

omit [Calls σ] in
theorem lead_ok (tells : Answers inst names res orig) {r r' : Ref} (h : roots.definition inst names r = ok r') : r' = lead res orig r := by
  unfold roots.definition at h
  obtain ⟨o, h1, h⟩ := bound h
  unfold lead
  rw [← tells.original _ _ h1]
  cases o with
  | none => exact tells.resolve _ _ h
  | some r1 => exact (ok_inj h).symm

omit [Foreign σ] [Calls σ] in
theorem same_ref {p q : Ref} {b} (h : core.tuple.PartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize p q = ok b) : b = true ↔ p = q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  unfold core.tuple.PartialEqPair.eq at h
  simp [core.cmp.PartialEqUsize] at h
  split at h
  next e => rw [← ok_inj h, e]; simp
  next e => rw [← ok_inj h]; simp [e]

omit [Calls σ] in
theorem exports_ok (tells : Answers inst names res orig) {r : Ref} {s : Symbol} {e} (own : ¬Undefined s) (shared : s.flags.val &&& 3 ≠ 2)
    (internal : inst.internal names r s ≠ ok true) (first : inst.suppressed names s ≠ ok true) (asked : Asked objects.val res orig policy r s)
    (h : roots.exports inst names policy objects r s = ok e) : e = true := by
  unfold roots.exports at h
  obtain ⟨b, h1, h⟩ := bound h
  split at h
  next u => exact (own ((undefined_ok h1).mp u)).elim
  obtain ⟨b1, h2, h⟩ := bound h
  split at h
  next u => exact (shared ((local_ok h2).mp u)).elim
  obtain ⟨b2, h3, h⟩ := bound h
  split at h
  next u => subst u; exact (internal h3).elim
  obtain ⟨b3, h4, h⟩ := bound h
  split at h
  next u => subst u; exact (first h4).elim
  split at h
  next => exact (ok_inj h).symm
  next all =>
  simp only [lift, bind_ok] at h
  have asked := asked.resolve_left all
  -- What the option for shared names finds.
  have visible : ∀ {e : Bool}, (if policy.export_dynamic = true then do
      let (i1, i2) ← roots.definition inst names r
      let o ← Slice.index_usize objects i1
      let s1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Symbol) o.symbols i2
      ok (decide (s1.flags &&& 4#u32 = 0#u32))
    else ok false : Result Bool) = ok e → (policy.export_dynamic = true ∧ ∀ o t, objects.val[(lead res orig r).1.val]? = some o →
      o.symbols.val[(lead res orig r).2.val]? = some t → t.flags.val &&& 4 = 0) → e = true := by
    rintro e h ⟨on, seen⟩
    rw [ite_eq_left on] at h
    obtain ⟨⟨i1, i2⟩, h5, h⟩ := bound h
    obtain ⟨o, h6, h⟩ := bound h
    obtain ⟨t, h7, h⟩ := bound h
    have at_ := lead_ok tells h5
    rw [← at_] at seen
    rw [← ok_inj h, decide_eq_true_iff, UScalar.eq_equiv, UScalar.val_and]
    exact seen o t (index_ok h6) (vec_ok h7)
  have flag : (s.flags &&& 32#u32 != 0#u32) = true ↔ s.flags.val &&& 0x20 ≠ 0 := by
    rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.val_and]; rfl
  split at h
  next =>
    obtain ⟨o, h5, h⟩ := bound h
    split at h
    next => exact (ok_inj h).symm
    next none_ =>
    obtain ⟨p, h6, h⟩ := bound h
    obtain ⟨b5, h7, h⟩ := bound h
    split at h
    next => exact (ok_inj h).symm
    next other =>
    refine visible h (asked.resolve_left ?_)
    rintro ⟨_, a | a⟩
    · rw [← tells.original _ _ h5] at a
      cases o with
      | none => cases a
      | some => exact none_ rfl
    · exact other ((same_ref h7).mpr ((tells.resolve _ _ h6).trans a))
  next no => exact visible h (asked.resolve_left fun a => no (flag.mpr a.1))

omit [Calls σ] in
/-- **A definition that is asked for is a root,** unless it lost its name. -/
theorem root_exact (tells : Answers inst names res orig) (numbered : ∀ o ∈ objects.val, Numbered o) {r : Ref} {o : Object} {s : Symbol} {x}
    (ho : objects.val[r.1.val]? = some o) (hs : o.symbols.val[r.2.val]? = some s) (kind : s.kind.val ≠ 3) (own : ¬Undefined s) (kept : ¬Dropped o s)
    (shared : s.flags.val &&& 3 ≠ 2) (internal : inst.internal names r s ≠ ok true) (first : inst.suppressed names s ≠ ok true)
    (wraps : inst.unwrapped names s (lead res orig r) ≠ ok true) (asked : Asked objects.val res orig policy r s)
    (defines : ∀ o t, objects.val[(lead res orig r).1.val]? = some o → o.symbols.val[(lead res orig r).2.val]? = some t → ¬Undefined t)
    (run : roots.root inst names policy objects r = ok x) : x = some (lead res orig r, true) := by
  unfold roots.root at run
  obtain ⟨o1, h1, run⟩ := bound run
  obtain ⟨s1, h2, run⟩ := bound run
  cases Option.some.inj ((index_ok h1).symm.trans ho)
  cases Option.some.inj ((vec_ok h2).symm.trans hs)
  split at run
  next k => exact (kind (by rw [k]; rfl)).elim
  obtain ⟨b, h3, run⟩ := bound run
  split at run
  next d => exact (kept ((discarded_ok (numbered _ (List.mem_of_getElem? ho)) (List.mem_of_getElem? hs) h3).mp d)).elim
  obtain ⟨e, h4, run⟩ := bound run
  cases exports_ok tells own shared internal first asked h4
  simp only [lift, bind_ok] at run
  obtain ⟨keep, _, run⟩ := bound run
  simp only [ite_true] at run
  obtain ⟨r1, h5, run⟩ := bound run
  cases lead_ok tells h5
  obtain ⟨⟨r2, e2⟩, h6, run⟩ := bound run
  obtain ⟨o2, h7, h6⟩ := bound h6
  obtain ⟨t, h8, h6⟩ := bound h6
  obtain ⟨b1, h9, h6⟩ := bound h6
  have there : b1 = false := by
    cases b1 with
    | false => rfl
    | true => exact (defines o2 t (index_ok h7) (vec_ok h8) ((undefined_ok h9).mp rfl)).elim
  subst there
  cases ok_inj h6
  simp only [Bool.not_false, decide_true, ite_true, decide_not, Bool.false_eq_true, not_false_eq_true] at run
  obtain ⟨b2, h10, run⟩ := bound run
  split at run
  next u => exact (own ((undefined_ok h10).mp u)).elim
  obtain ⟨b3, h11, run⟩ := bound run
  split at run
  next u => subst u; exact (wraps h11).elim
  exact (ok_inj run).symm

/-- What `root` answers for a symbol is queued, and exported if it says so. -/
def Listed (inst : roots.Names N) (names : N) (policy : roots.Policy) (objects : Slice Object) (q : List Ref) (out : List (Ref × Ref)) (r : Ref) : Prop :=
  ∃ x, roots.root inst names policy objects r = ok x ∧ ∀ r' e, x = some (r', e) → r' ∈ q ∧ (e = true → (r, r') ∈ out)

omit [Calls σ] in
theorem Listed.mono {q q' : List Ref} {out out' : List (Ref × Ref)} {r : Ref} (h : Listed inst names policy objects q out r) (queue : ∀ r ∈ q, r ∈ q')
    (more : ∀ r ∈ out, r ∈ out') : Listed inst names policy objects q' out' r := by
  obtain ⟨x, run, all⟩ := h
  exact ⟨x, run, fun r' e h => ⟨queue _ (all r' e h).1, fun on => more _ ((all r' e h).2 on)⟩⟩

omit [Foreign σ] [Calls σ] in
theorem next_number {a b : Std.Usize} {it o} (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a, b⟩ = ok (o, it)) :
    (o = none ∧ b.val ≤ a.val) ∨ o = some a ∧ a.val < b.val ∧ ∃ c : Std.Usize, it = ⟨c, b⟩ ∧ c.val = a.val+1 := by
  by_cases lt : a.val < b.val
  · obtain ⟨⟨o', it'⟩, run, rfl, v, e⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨a, b⟩ lt)
    cases ok_inj (h.symm.trans run)
    obtain ⟨c, d⟩ := it
    cases e
    exact .inr ⟨rfl, lt, c, rfl, v⟩
  · have : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a, b⟩ = ok (none, ⟨a, b⟩) := by
      simp [core.iter.range.IteratorRange.next, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, lt]
    cases ok_inj (h.symm.trans this)
    exact .inl ⟨rfl, by omega⟩

omit [Calls σ] in
theorem object_ok {q q' : Queue} {out out' : alloc.vec.Vec (Ref × Ref)} {oi n : Std.Usize}
    (run : roots.symbols_loop0_loop0 inst ⟨0#usize, n⟩ q names policy objects out oi = ok (q', out')) :
    (∀ r ∈ q.val, r ∈ q'.val) ∧ (∀ r ∈ out.val, r ∈ out'.val) ∧
      ∀ si : Std.Usize, si.val < n.val → Listed inst names policy objects q'.val out'.val (oi, si) := by
  unfold roots.symbols_loop0_loop0 at run
  refine PartialLoop.returns (fun x : core.ops.range.Range Std.Usize × Queue × alloc.vec.Vec (Ref × Ref) =>
      x.1.end = n ∧ (∀ r ∈ q.val, r ∈ x.2.1.val) ∧ (∀ r ∈ out.val, r ∈ x.2.2.val) ∧
      ∀ si : Std.Usize, si.val < x.1.start.val → Listed inst names policy objects x.2.1.val x.2.2.val (oi, si))
    (fun y => (∀ r ∈ q.val, r ∈ y.1.val) ∧ (∀ r ∈ out.val, r ∈ y.2.val) ∧
      ∀ si : Std.Usize, si.val < n.val → Listed inst names policy objects y.1.val y.2.val (oi, si)) ?_
    ⟨rfl, fun _ h => h, fun _ h => h, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩ run
  rintro ⟨⟨a, b⟩, q1, out1⟩ x ⟨rfl, queue, more, past⟩ step
  dsimp only at queue more past step
  unfold roots.symbols_loop0_loop0.body at step
  obtain ⟨⟨o, it⟩, hn, step⟩ := bound step
  rcases next_number hn with ⟨rfl, done⟩ | ⟨rfl, _, c, rfl, count⟩
  · cases ok_inj step
    exact ⟨queue, more, fun si lt => past si (Nat.lt_of_lt_of_le lt done)⟩
  simp only [uncurry] at step
  obtain ⟨x1, hr, step⟩ := bound step
  have finish : ∀ (q2 : Queue) (out2 : alloc.vec.Vec (Ref × Ref)), (∀ r ∈ q1.val, r ∈ q2.val) → (∀ r ∈ out1.val, r ∈ out2.val) →
      (∀ r' e, x1 = some (r', e) → r' ∈ q2.val ∧ (e = true → ((oi, a), r') ∈ out2.val)) →
      b = b ∧ (∀ r ∈ q.val, r ∈ q2.val) ∧ (∀ r ∈ out.val, r ∈ out2.val) ∧
        ∀ si : Std.Usize, si.val < c.val → Listed inst names policy objects q2.val out2.val (oi, si) := by
    intro q2 out2 up up' now
    refine ⟨rfl, fun r h => up r (queue r h), fun r h => up' r (more r h), fun si lt => ?_⟩
    rw [count] at lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | e
    · exact Listed.mono (past si lt) up up'
    · cases UScalar.eq_of_val_eq e
      exact ⟨x1, hr, now⟩
  cases x1 with
  | none => cases ok_inj step; exact finish _ _ (fun _ h => h) (fun _ h => h) nofun
  | some p =>
    obtain ⟨r1, e⟩ := p
    simp only [uncurry] at step
    obtain ⟨q2, hq, step⟩ := bound step
    have hq := push_ok hq
    split at step
    next =>
      obtain ⟨out2, hw, step⟩ := bound step
      have hw := push_ok hw
      cases ok_inj step
      refine finish _ _ (fun r h => by rw [hq]; exact List.mem_append_left _ h) (fun r h => by rw [hw]; exact List.mem_append_left _ h) fun r' e' h => ?_
      cases h
      exact ⟨by rw [hq]; simp, fun _ => by rw [hw]; simp⟩
    next off =>
      cases ok_inj step
      refine finish _ _ (fun r h => by rw [hq]; exact List.mem_append_left _ h) (fun _ h => h) fun r' e' h => ?_
      cases h
      exact ⟨by rw [hq]; simp, fun on => (off on).elim⟩

omit [Calls σ] in
/-- **Every symbol of the link is asked for.** -/
theorem symbols_exact {q q' : Queue} {active : Slice Bool} {out : alloc.vec.Vec (Ref × Ref)}
    (run : roots.symbols inst q names policy objects active = ok (out, q')) : (∀ r ∈ q.val, r ∈ q'.val) ∧
      ∀ (r : Ref) o, active.val[r.1.val]? = some true → objects.val[r.1.val]? = some o → r.2.val < o.symbols.val.length →
        Listed inst names policy objects q'.val out.val r := by
  unfold roots.symbols at run
  obtain ⟨i, h1, run⟩ := bound run
  obtain ⟨it, h2, run⟩ := bound run
  cases ok_inj h1
  cases ok_inj h2
  unfold roots.symbols_loop0 at run
  let K (n : Nat) (q1 : Queue) (out1 : alloc.vec.Vec (Ref × Ref)) : Prop := (∀ r ∈ q.val, r ∈ q1.val) ∧
    ∀ (r : Ref) o, r.1.val < n → active.val[r.1.val]? = some true → objects.val[r.1.val]? = some o → r.2.val < o.symbols.val.length →
      Listed inst names policy objects q1.val out1.val r
  refine PartialLoop.returns (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Bool) × Queue × alloc.vec.Vec (Ref × Ref) =>
      x.1.iter.slice.val = active.val ∧ x.1.count.val = x.1.iter.i ∧ K x.1.iter.i x.2.1 x.2.2)
    (fun y : alloc.vec.Vec (Ref × Ref) × Queue => (∀ r ∈ q.val, r ∈ y.2.val) ∧
      ∀ (r : Ref) o, active.val[r.1.val]? = some true → objects.val[r.1.val]? = some o → r.2.val < o.symbols.val.length →
        Listed inst names policy objects y.2.val y.1.val r) ?_
    ⟨rfl, rfl, fun _ h => h, fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩ run
  rintro ⟨it, q1, out1⟩ x ⟨same, count, queue, past⟩ step
  dsimp only at same count queue past step
  unfold roots.symbols_loop0.body at step
  obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
  rcases next_counted count hn with ⟨rfl, done⟩ | ⟨c, rfl, at_, next, count1⟩
  · cases ok_inj step
    rw [same] at done
    exact ⟨queue, fun r o on => past r o (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp on).1 done) on⟩
  rw [same] at at_
  simp only [uncurry] at step
  split at step
  swap
  next off =>
    cases ok_inj step
    refine ⟨by rw [next]; exact same, by rw [count1, next], queue, fun r o lt on => ?_⟩
    rw [next] at lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | e
    · exact past r o lt on
    · rw [e, at_] at on
      exact (off (Option.some.inj on)).elim
  obtain ⟨o1, ho, step⟩ := bound step
  have ho := index_ok ho
  obtain ⟨⟨q2, out2⟩, hr, step⟩ := bound step
  cases ok_inj step
  obtain ⟨up, up', all⟩ := object_ok hr
  refine ⟨by rw [next]; exact same, by rw [count1, next], fun r h => up r (queue r h), fun r o lt on ho' inside => ?_⟩
  rw [next] at lt
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | e
  · exact Listed.mono (past r o lt on ho' inside) up up'
  · obtain ⟨r1, r2⟩ := r
    have : r1 = it.count := UScalar.eq_of_val_eq (by rw [count]; exact e)
    subst this
    cases Option.some.inj (ho'.symm.trans ho)
    exact all r2 (by simpa using inside)

#print axioms root_exact
#print axioms symbols_exact
end WasmReach
