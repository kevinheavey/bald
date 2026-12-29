import WasmReachRoots

/-! The ordered walk: the worklist, then the roots of each archive member that it made live, until neither adds anything. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReach
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem Rooted.mono {o : Object} {oi find} {p p' : Ref → Prop} {d d' : Reachable} (h : Rooted o oi find p d) (up : ∀ r, p r → p' r)
    (data : ∀ r, held d r → held d' r) : Rooted o oi find p' d' where
  constructors c mem s hs := ⟨fun e => up _ ((h.constructors c mem s hs).1 e), fun e l r k => up _ ((h.constructors c mem s hs).2 e l r k)⟩
  used si s hs one two := up _ (h.used si s hs one two)
  retained di c hc one two := data _ (h.retained di c hc one two)

/-- Each promoted member has its roots. -/
def Promoted (objs : List Object) (res : Ref → Ref) (find : Str → Option Ref) (q : List Ref) (m : Marks) (w : alloc.vec.Vec Bool) : Prop :=
  ∀ (i : Std.Usize) o, w.val[i.val]? = some true → objs[i.val]? = some o → Rooted o i find (Covered res q m) m.data

theorem Promoted.mono {objs res find q q' m m' w} (h : Promoted objs res find q m w) (up : ∀ r, Covered res q m r → Covered res q' m' r)
    (le : Le m m') : Promoted objs res find q' m' w := fun i o hw ho => (h i o hw ho).mono up le.data

variable {objects : Slice Object} {res : Ref → Ref} {find : Str → Option Ref} {T K : Type} {inst : core.ops.function.Fn T Ref Ref} {resolve : T}
  {look : core.ops.function.Fn K Str (Option Ref)} {kept : K}

omit [Calls σ] in
/-- Roots of a live file keep the invariant. -/
theorem Seeded.inv {o : Object} {oi : Std.Usize} {q q' : List Ref} {m : Marks} {d'} (h : Seeded o oi q q' m.data d')
    (at_ : objects.val[oi.val]? = some o) (inv : Inv objects.val res q m) : Inv objects.val res q' { m with data := d' } ∧
      Le m { m with data := d' } ∧ ∀ r, Covered res q m r → Covered res q' { m with data := d' } r := by
  have le : Le m { m with data := d' } := { Le.refl m with data := h.data }
  have up : ∀ r, Covered res q m r → Covered res q' { m with data := d' } r := fun r c => c.imp (h.queue r) id
  refine ⟨⟨⟨inv.sound.symbols, inv.sound.code, h.good⟩, fun r o' s hr ho hs own => Defined.le le (inv.defined r o' s hr ho hs own),
    fun r o' c hr ho hc n mem => up _ (inv.code r o' c hr ho hc n mem), fun r o' c hr ho hc n mem => ?_⟩, le, up⟩
  rcases h.new r hr with hr | ⟨e, c', hc', all⟩
  · exact up _ (inv.data r o' c hr ho hc n mem)
  · rw [e] at ho
    cases Option.some.inj (ho.symm.trans at_)
    cases Option.some.inj (hc'.symm.trans hc)
    exact .inl (e ▸ all n mem)

/-- What promoting the reached members leaves. -/
structure Promotion (objs : List Object) (res : Ref → Ref) (find : Str → Option Ref) (q q' : List Ref) (m m' : Marks)
    (v v' : alloc.vec.Vec Bool) (list : List Std.Usize) : Prop where
  inv : Inv objs res q' m'
  le : Le m m'
  symbols : m'.symbols = m.symbols
  covers : ∀ r, Covered res q m r → Covered res q' m' r
  promoted : Promoted objs res find q' m' v'
  grows : ∀ i : Std.Usize, v.val[i.val]? = some true → v'.val[i.val]? = some true
  /-- Only the promoted members have more marked. -/
  home : ∀ i, Present m' i → Present m i ∨ v'.val[i.val]? = some true ∧ i ∈ list

theorem promote_exact (numbered : ∀ o ∈ objects.val, Numbered o) (finds : ∀ n r, look.call kept n = ok r → r = find n) {q q' : Queue} {m m' : Marks} {v v' : alloc.vec.Vec Bool}
    {it : alloc.vec.Vec Std.Usize} (inv : Inv objects.val res q.val m) (promoted : Promoted objects.val res find q.val m v)
    (run : reach.reach_loop0_loop0 look it q m v objects kept = ok (q', m', v')) :
    Promotion objects.val res find q.val q'.val m m' v v' it.val ∧ ∀ i ∈ it.val, v'.val[i.val]? = some true := by
  unfold reach.reach_loop0_loop0 at run
  refine PartialLoop.returns (fun x : alloc.vec.Vec Std.Usize × Queue × Marks × alloc.vec.Vec Bool =>
      Promotion objects.val res find q.val x.2.1.val m x.2.2.1 v x.2.2.2 it.val ∧ (∀ i ∈ it.val, x.2.2.2.val[i.val]? = some true ∨ i ∈ x.1.val) ∧
        ∀ i ∈ x.1.val, i ∈ it.val)
    (fun y => Promotion objects.val res find q.val y.1.val m y.2.1 v y.2.2 it.val ∧ ∀ i ∈ it.val, y.2.2.val[i.val]? = some true) ?_
    ⟨⟨inv, .refl _, rfl, fun _ h => h, promoted, fun _ h => h, fun _ h => .inl h⟩, fun _ h => .inr h, fun _ h => h⟩ run
  rintro ⟨it1, q1, m1, v1⟩ x ⟨here, left, listed⟩ step
  dsimp only at here left listed step
  unfold reach.reach_loop0_loop0.body at step
  obtain ⟨⟨o, it2⟩, hn, step⟩ := bound step
  unfold alloc.vec.into_iter.IteratorIntoIter.next at hn
  split at hn
  next none =>
    cases ok_inj hn
    cases ok_inj step
    exact ⟨here, fun i mem => (left i mem).resolve_right (by rw [none]; simp)⟩
  next oi rest more =>
    cases ok_inj hn
    obtain ⟨⟨_, back⟩, hv, step⟩ := bound step
    obtain ⟨old, put⟩ := vec_set hv
    obtain ⟨o1, ho, step⟩ := bound step
    have ho := index_ok ho
    obtain ⟨⟨q2, d2⟩, hr, step⟩ := bound step
    cases ok_inj step
    obtain ⟨seeded, rooted⟩ := root_file_exact finds (numbered _ (List.mem_of_getElem? ho)) here.inv.sound.data hr
    obtain ⟨inv2, le, up⟩ := seeded.inv ho here.inv
    have set : ∀ i : Std.Usize, (back true).val[i.val]? = some true ↔ i = oi ∨ v1.val[i.val]? = some true := by
      intro i
      rw [put, List.getElem?_set]
      by_cases e : oi = i
      · subst e
        simp [(List.getElem?_eq_some_iff.mp old).1]
      · rw [ite_eq_right fun h => e (UScalar.eq_of_val_eq h)]
        simp [Ne.symm e]
    refine ⟨⟨inv2, here.le.trans le, here.symbols, fun r c => up r (here.covers r c), fun i o hw ho' => ?_, fun i h => (set i).mpr (.inr (here.grows i h)), fun i h => ?_⟩,
      fun i mem => ?_, fun i mem => listed i (by rw [more]; exact List.mem_cons_of_mem _ (by simpa using mem))⟩
    · rcases (set i).mp hw with rfl | hw
      · cases Option.some.inj (ho'.symm.trans ho)
        exact rooted.mono (fun r mem => .inl mem) fun _ h => h
      · exact (here.promoted i o hw ho').mono up le.data
    · have old : Present m1 i → Present m i ∨ (back true).val[i.val]? = some true ∧ i ∈ it.val := fun h =>
        (here.home i h).imp id fun h => ⟨(set i).mpr (.inr h.1), h.2⟩
      obtain ⟨r, rfl, h⟩ := h
      rcases h with h | h | h
      · exact old ⟨r, rfl, .inl h⟩
      · rcases seeded.new r h with h | ⟨e, _⟩
        · exact old ⟨r, rfl, .inr (.inl h)⟩
        · exact .inr ⟨(set _).mpr (.inl e), e ▸ listed oi (by rw [more]; simp)⟩
      · exact old ⟨r, rfl, .inr (.inr h)⟩
    · rcases left i mem with h | h
      · exact .inl ((set i).mpr (.inr h))
      · rw [more, List.mem_cons] at h
        rcases h with rfl | h
        · exact .inl ((set _).mpr (.inl rfl))
        · exact .inr (by simpa using h)

/-- **What the ordered walk leaves.** -/
structure Walked (objs : List Object) (res : Ref → Ref) (find : Str → Option Ref) (q : List Ref) (m m' : Marks) (a b : reach.Members) : Prop where
  /-- The marks are closed. -/
  inv : Inv objs res [] m'
  le : Le m m'
  /-- All that was queued is marked. -/
  queued : ∀ r ∈ q, held m'.symbols (res r)
  /-- An archive member has its roots, or no live definition. -/
  members : ∀ i : Std.Usize, a.waiting.val[i.val]? = some true ∨ i ∈ a.reached.val → b.promoted.val[i.val]? = some true ∨ ¬Touched objs m' i
  promoted : Promoted objs res find [] m' b.promoted
  kept : ∀ i : Std.Usize, a.promoted.val[i.val]? = some true → b.promoted.val[i.val]? = some true
  /-- Files with something marked have a live definition, except those that had it before. -/
  home : ∀ first, Home objs first m → Home objs first m'

theorem reach_exact (numbered : ∀ o ∈ objects.val, Numbered o) (resolves : ∀ r r', inst.call resolve r = ok r' → r' = res r)
    (finds : ∀ n r, look.call kept n = ok r → r = find n) {q q' : Queue} {m m' : Marks} {a b : reach.Members}
    (inv : Inv objects.val res q.val m) (waits : Waits objects.val m a.waiting) (promoted : Promoted objects.val res find q.val m a.promoted)
    (early : ∀ i ∈ a.reached.val, Touched objects.val m i) (run : reach.reach inst look q m a objects resolve kept = ok (.Ok (), q', m', b)) : Walked objects.val res find q.val m m' a b := by
  unfold reach.reach reach.reach_loop0 at run
  let K (q1 : List Ref) (m1 : Marks) (a1 : reach.Members) : Prop :=
    Inv objects.val res q1 m1 ∧ Le m m1 ∧ (∀ r, Covered res q.val m r → Covered res q1 m1 r) ∧ Waits objects.val m1 a1.waiting ∧
    Promoted objects.val res find q1 m1 a1.promoted ∧
    (∀ i : Std.Usize, a.waiting.val[i.val]? = some true ∨ i ∈ a.reached.val →
      a1.waiting.val[i.val]? = some true ∨ i ∈ a1.reached.val ∨ a1.promoted.val[i.val]? = some true) ∧
    (∀ i : Std.Usize, a.promoted.val[i.val]? = some true → a1.promoted.val[i.val]? = some true) ∧
    (∀ first, Home objects.val first m → Home objects.val first m1) ∧ ∀ i ∈ a1.reached.val, Touched objects.val m1 i
  refine PartialLoop.returns (fun x : Queue × Marks × reach.Members => K x.1.val x.2.1 x.2.2)
    (fun y => y.1 = .Ok () → Walked objects.val res find q.val m y.2.2.1 a y.2.2.2) ?_
    ⟨inv, .refl _, fun _ h => h, waits, promoted, fun i h => h.imp id .inl, fun _ h => h, fun _ h => h, early⟩ run rfl
  rintro ⟨q1, m1, a1⟩ x ⟨inv, le, covers, waits, promoted, status, keep, home, early⟩ step
  dsimp only at inv le covers waits promoted status keep home early step
  unfold reach.reach_loop0.body at step
  obtain ⟨⟨r, q2, m2, a2⟩, hd, step⟩ := bound step
  obtain ⟨cf, hcf, step⟩ := bound step
  cases r with
  | Err err =>
    cases ok_inj hcf
    obtain ⟨r5, h5, step⟩ := bound step
    cases ok_inj step
    exact fun e => (residual_err h5 _ e).elim
  | Ok nothing =>
  cases nothing
  cases ok_inj hcf
  obtain ⟨empty, round⟩ := drain_exact numbered (fun r r' h => resolves r r' h) inv waits hd
  have status2 : ∀ i : Std.Usize, a.waiting.val[i.val]? = some true ∨ i ∈ a.reached.val →
      a2.waiting.val[i.val]? = some true ∨ i ∈ a2.reached.val ∨ a2.promoted.val[i.val]? = some true := by
    intro i h
    rcases status i h with h | h | h
    · exact (round.moves.waiting i h).imp id .inl
    · exact .inr (.inl (round.moves.reached i h))
    · exact .inr (.inr (by rw [round.moves.promoted]; exact h))
  have promoted2 : Promoted objects.val res find q2.val m2 a2.promoted := by
    rw [round.moves.promoted]; exact promoted.mono round.covers round.le
  have keep2 : ∀ i : Std.Usize, a.promoted.val[i.val]? = some true → a2.promoted.val[i.val]? = some true := by
    rw [round.moves.promoted]; exact keep
  simp only [uncurry] at step
  obtain ⟨b1, hb, step⟩ := bound step
  split at step
  next done =>
    cases ok_inj step
    have none_ : a2.reached.val = [] := by
      subst done
      simpa [alloc.vec.Vec.is_empty] using hb
    intro _
    have inv2 := round.inv
    rw [empty] at inv2 promoted2
    refine ⟨inv2, le.trans round.le, fun r mem => ?_, fun i h => ?_, promoted2, keep2, fun first h => round.home first (home first h)⟩
    · have := round.covers r (covers r (.inl mem))
      rw [empty] at this
      exact this.resolve_left (by simp)
    · rcases status2 i h with h | h | h
      · exact .inr (round.waits i h)
      · rw [none_] at h; cases h
      · exact .inl h
  next =>
    obtain ⟨⟨s0, back⟩, hm, step⟩ := bound step
    cases ok_inj hm
    obtain ⟨s1, hs, step⟩ := bound step
    obtain ⟨⟨v1, v2⟩, ht, step⟩ := bound step
    obtain ⟨it, hi, step⟩ := bound step
    obtain ⟨⟨q3, m3, v3⟩, hp, step⟩ := bound step
    cases ok_inj step
    obtain ⟨_, run', perm, _⟩ := Straight.result (core.slice.Slice.sort_unstable_unsigned.spec core.cmp.OrdUsize a2.reached.slice)
    have hs : core.slice.Slice.sort_unstable_unsigned core.cmp.OrdUsize a2.reached.slice = ok s1 := hs
    cases ok_inj (hs.symm.trans run')
    have taken : v1.val = s1.val := by
      unfold core.mem.take at ht
      obtain ⟨d, _, ht⟩ := bound ht
      cases ok_inj ht; rfl
    have emptied : v2.val = [] := by
      unfold core.mem.take at ht
      obtain ⟨d, hd, ht⟩ := bound ht
      cases ok_inj ht
      cases ok_inj hd; rfl
    cases ok_inj hi
    obtain ⟨p, all⟩ := promote_exact numbered finds round.inv promoted2 hp
    have same : ∀ i, i ∈ a2.reached.val ↔ i ∈ v1.val := fun i => by rw [taken]; exact perm.mem_iff.symm
    refine ⟨p.inv, (le.trans round.le).trans p.le, fun r c => p.covers r (round.covers r (covers r c)), fun i w => ?_, p.promoted, fun i h => ?_,
      fun i h => p.grows i (keep2 i h), fun first h i there => ?_, fun i h => by rw [emptied] at h; cases h⟩
    · rintro ⟨r, o, s, e, h, ho, hs, own⟩
      rw [p.symbols] at h
      exact round.waits i w ⟨r, o, s, e, h, ho, hs, own⟩
    · rcases status2 i h with h | h | h
      · exact .inl h
      · exact .inr (.inr (all i ((same i).mp h)))
      · exact .inr (.inr (p.grows i h))
    · have live : ∀ {i}, Touched objects.val m2 i → Touched objects.val m3 i := fun h => h.mono p.le.symbols
      rcases p.home i there with there | ⟨_, mem⟩
      · exact (round.home first (home first h) i there).imp id live
      · refine .inr (live ?_)
        rcases round.live i ((same i).mpr mem) with mem | h
        · exact (early i mem).mono round.le.symbols
        · exact h

#print axioms reach_exact
end WasmReach
