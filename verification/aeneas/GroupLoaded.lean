import GroupMember

/-! `extracted`, when a group was read again: `GroupPasses` notes the symbols of the member at once. -/
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_group_passes
open bald_resolve_extract_pipeline.bald_resolve_group_growing
open bald_resolve_extract_pipeline.bald_input_facts.member (LazySym)
open bald_resolve_extract_pipeline.bald_resolve_lazy_table (LazyTable EntryRef)
namespace GroupNotes
open GroupTrack (Notes)
open LoopWalk
open bald_resolve_extract_pipeline.bald_resolve_scan_order (Visit)
variable {σ : Type} [Foreign σ] [Calls σ]
set_option maxRecDepth 100000

theorem reference_exact (g : GroupPasses) (n : Slice Std.U8) (k : Reference) (e : Kind) (same : ∀ f, refer f k = result f e) (v : Visit) {β : Type} (F : GroupPasses → β) {r : β}
    (run : (do
      let (b, g1) ← g.reference (σ := σ) n k
      if b then do
        let p ← bald_resolve_scan_order.Visit.group_pass v
        let (_, hs) ← std.collections.hash.set.HashSet.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) g1.changed p
        ok (F { g1 with changed := hs })
      else ok (F g1)) = ok r) : ∃ g', g.note (σ := σ) v n e = ok g' ∧ r = F g' := by
  obtain ⟨x, put, h1, h2, -⟩ := entry_exact (σ := σ) g.flags n
  have ran : g.reference (σ := σ) n k = ok ((result (look g.flags n.val) e).1, { g with flags := ⟨(put (result (look g.flags n.val) e).2).entries⟩ }) := by
    unfold GroupPasses.reference
    refine (Straight.pass h1 _).trans ((Straight.pass h2 _).trans ?_)
    exact (Straight.pass ((refers _ k).trans (congrArg ok (same _))) _).trans rfl
  have run := (Straight.pass ran _).symm.trans run
  unfold GroupPasses.note
  obtain ⟨b, c, ins, -⟩ := insert_exact g.changed v
  cases grows : (result (look g.flags n.val) e).1 with
  | false =>
    rw [grows] at run
    refine ⟨_, (Straight.pass h1 _).trans ((Straight.pass h2 _).trans ((Straight.pass (note_result e _) _).trans ?_)), (ParseRun.same run).symm⟩
    rw [show result (look g.flags n.val) e = (false, (result (look g.flags n.val) e).2) by rw [← grows]]; rfl
  | true =>
    rw [grows] at run
    have run := (Straight.pass (x := (v.rank, v.pass)) rfl _).symm.trans run
    have run := (Straight.pass ins _).symm.trans run
    refine ⟨_, (Straight.pass h1 _).trans ((Straight.pass h2 _).trans ((Straight.pass (note_result e _) _).trans ?_)), (ParseRun.same run).symm⟩
    rw [show result (look g.flags n.val) e = (true, (result (look g.flags n.val) e).2) by rw [← grows]]
    exact (Straight.pass (x := (v.rank, v.pass)) rfl _).trans ((Straight.pass ins _).trans rfl)

theorem weak_quiet (f : Std.U8) : (refer f .Weak).1 = false := by
  unfold refer; split
  · rfl
  · dsimp only; split
    · rfl
    · split <;> rfl

theorem weak_exact {g g1 : GroupPasses} {n : Slice Std.U8} {b : Bool} (v : Visit) (run : g.reference (σ := σ) n .Weak = ok (b, g1)) : g.note (σ := σ) v n .WeakReference = ok g1 := by
  obtain ⟨x, put, h1, h2, -⟩ := entry_exact (σ := σ) g.flags n
  unfold GroupPasses.reference at run
  have run := (Straight.pass h1 _).symm.trans run
  have run := (Straight.pass h2 _).symm.trans run
  have run := (Straight.pass (refers _ _) _).symm.trans run
  cases ParseRun.same run
  unfold GroupPasses.note
  refine (Straight.pass h1 _).trans ((Straight.pass h2 _).trans ((Straight.pass (note_result .WeakReference _) _).trans ?_))
  have quiet : result (look g.flags n.val) .WeakReference = (false, (refer (look g.flags n.val) .Weak).2) := Prod.ext (weak_quiet _) rfl
  rw [quiet]; rfl

theorem define_exact {g g1 : GroupPasses} {n : Slice Std.U8} (weak : Bool) (v : Visit) (run : g.definition (σ := σ) n weak = ok g1) :
    g.note (σ := σ) v n (if weak then .WeakDefinition else .StrongDefinition) = ok g1 := by
  obtain ⟨x, put, h1, h2, -⟩ := entry_exact (σ := σ) g.flags n
  unfold GroupPasses.definition at run
  have run := (Straight.pass h1 _).symm.trans run
  have run := (Straight.pass h2 _).symm.trans run
  have run := (Straight.pass (defines _ _) _).symm.trans run
  cases ParseRun.same run
  unfold GroupPasses.note
  refine (Straight.pass h1 _).trans ((Straight.pass h2 _).trans ((Straight.pass (note_result _ _) _).trans ?_))
  cases weak <;> rfl

/-- The symbols of one item are noted. -/
def Does (num : List Std.U8 → Nat) {T : Type} (P : T → List Rec → Prop) (x : T) (a b : GroupPasses) : Prop :=
  Same a b ∧ ∃ rs, P x rs ∧ ∀ s, Holds num a s → ∃ s', Runs num rs s s' ∧ Holds num b s'

theorem does_all {num : List Std.U8 → Nat} {T : Type} {P : T → List Rec → Prop} {l : List T} {a b : GroupPasses} (h : Walk (Does num P) l a b) : Same a b ∧ ∃ rs, Each P l rs ∧ ∀ s, Holds num a s → ∃ s', Runs num rs s s' ∧ Holds num b s' := by
  induction h with
  | nil => exact ⟨⟨rfl, rfl, rfl⟩, [], .nil, fun s h => ⟨s, .nil, h⟩⟩
  | cons st _ ih =>
    obtain ⟨⟨a, b, c⟩, rs, p, q⟩ := st
    obtain ⟨⟨a', b', c'⟩, rs', p', q'⟩ := ih
    refine ⟨⟨a'.trans a, b'.trans b, c'.trans c⟩, _, .cons p p', fun s h => ?_⟩
    obtain ⟨t, r1, h1⟩ := q s h
    obtain ⟨u, r2, h2⟩ := q' t h1
    exact ⟨u, runs_append r1 r2, h2⟩

variable {num : List Std.U8 → Nat}

/-- One symbol is noted. -/
theorem does_one (inj : ∀ a b, num a = num b → a = b) {T : Type} {P : T → List Rec → Prop} {x : T} {a b : GroupPasses} {v : Visit} {n : Slice Std.U8} {e : Kind} (run : a.note (σ := σ) v n e = ok b) (p : P x [(v, n, .Eager e)]) : Does num P x a b := by
  refine ⟨event_same ((note_replay a v n e).symm.trans run), _, p, fun s h => ?_⟩
  obtain ⟨g', run', -, es, lead, h'⟩ := note_exact (σ := σ) inj h n e v
  cases ParseRun.same (run.symm.trans run')
  exact ⟨_, .cons lead .nil, h'⟩

/-- Nothing is noted. -/
theorem does_none {T : Type} {P : T → List Rec → Prop} {x : T} {a : GroupPasses} (p : P x []) : Does num P x a a := ⟨⟨rfl, rfl, rfl⟩, [], p, fun s h => ⟨s, .nil, h⟩⟩

abbrev Fields := std.collections.hash.map.HashMap (alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)) Std.U8 × alloc.vec.Vec Eager × Std.Usize × Changed × Option deferred.Deferred
def fields (g : GroupPasses) : Fields := (g.flags, g.eager, g.read, g.changed, g.deferred)
def whole (f : Fields) : GroupPasses := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2⟩

variable {R : Type} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))} {rename : R} {lazy : LazyTable} {v : Visit}

theorem note_asks (inj : ∀ a b, num a = num b → a = b) {it : core.slice.iter.Iter LazySym} {g : GroupPasses} {o} (run : GroupPasses.extracted_loop0 (σ := σ) names it g rename = ok o) :
    ∃ g', Walk (Does num (Asks names rename v)) (items it) g g' ∧ o = fields g' := by
  unfold GroupPasses.extracted_loop0 at run
  exact walk items fields (Does num (Asks names rename v)) (fun it g r body => by
    unfold GroupPasses.extracted_loop0.body at body
    dsimp only at body
    rcases next_item it with ⟨e, n⟩ | ⟨x, it', e, n⟩
    · have body := (Straight.pass n _).symm.trans body
      exact .inl ⟨e, (ParseRun.same body).symm⟩
    · have body := (Straight.pass n _).symm.trans body
      refine .inr ⟨x, items it', it', ?_⟩
      cases x with
      | WeakUndef nm =>
        obtain ⟨o, call, body⟩ := ParseRun.bind_ok.mp body
        obtain ⟨m, called, body⟩ := ParseRun.bind_ok.mp body
        have called := opened called
        obtain ⟨⟨b, g1⟩, ref, body⟩ := ParseRun.bind_ok.mp body
        exact ⟨g1, e, rfl, does_one inj (weak_exact v ref) ⟨_, ⟨o, call, called⟩, rfl⟩, (ParseRun.same body).symm⟩
      | _ => exact ⟨g, e, rfl, does_none rfl, (ParseRun.same body).symm⟩) _ rfl run

theorem note_gives (inj : ∀ a b, num a = num b → a = b) {it : core.slice.iter.Iter LazySym} {g : GroupPasses} {o} (run : GroupPasses.extracted_loop2 (σ := σ) it g.flags g.eager g.read g.changed g.deferred = ok o) :
    ∃ g', Walk (Does num (Gives v)) (items it) g g' ∧ o = fields g' := by
  unfold GroupPasses.extracted_loop2 at run
  obtain ⟨st, h, same⟩ := walk (St := Fields) items id (fun x a b => Does num (Gives v) x (whole a) (whole b)) (fun it g r body => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := g
    unfold GroupPasses.extracted_loop2.body at body
    dsimp only at body
    rcases next_item it with ⟨e, n⟩ | ⟨x, it', e, n⟩
    · have body := (Straight.pass n _).symm.trans body
      exact .inl ⟨e, (ParseRun.same body).symm⟩
    · have body := (Straight.pass n _).symm.trans body
      refine .inr ⟨x, items it', it', ?_⟩
      cases x with
      | Def nm =>
        obtain ⟨g1, ref, body⟩ := ParseRun.bind_ok.mp body
        exact ⟨fields g1, e, rfl, does_one inj (define_exact true v ref) rfl, (ParseRun.same body).symm⟩
      | StrongDef nm =>
        obtain ⟨g1, ref, body⟩ := ParseRun.bind_ok.mp body
        exact ⟨fields g1, e, rfl, does_one inj (define_exact false v ref) rfl, (ParseRun.same body).symm⟩
      | _ => exact ⟨(a1, a2, a3, a4, a5), e, rfl, does_none rfl, (ParseRun.same body).symm⟩) _ (st := fields g) rfl run
  refine ⟨whole st, ?_, same⟩
  have lift_ {l : List LazySym} {a b : Fields} (w : Walk (fun x a b => Does num (Gives v) x (whole a) (whole b)) l a b) : Walk (Does num (Gives v)) l (whole a) (whole b) := by
    induction w with
    | nil => exact .nil
    | cons s _ ih => exact .cons s ih
  exact lift_ h

theorem note_uses (inj : ∀ a b, num a = num b → a = b) {it : Pairs} {g : GroupPasses} {o} (run : GroupPasses.extracted_loop1 (σ := σ) names it g lazy v rename = ok o) :
    ∃ g', Walk (Does num (Uses names rename lazy v)) (pairs it) g g' ∧ o = fields g' := by
  unfold GroupPasses.extracted_loop1 at run
  exact walk pairs fields (Does num (Uses names rename lazy v)) (fun it g r body => by
    unfold GroupPasses.extracted_loop1.body at body
    dsimp only at body
    obtain ⟨o, it', n, ⟨e, rfl⟩ | ⟨⟨x, entry⟩, e, rfl⟩⟩ := next_pair it
    · have body := (Straight.pass n _).symm.trans body
      exact .inl ⟨e, (ParseRun.same body).symm⟩
    · have body := (Straight.pass n _).symm.trans body
      refine .inr ⟨(x, entry), pairs it', it', ?_⟩
      cases x with
      | StrongUndef nm =>
        obtain ⟨o, call, body⟩ := ParseRun.bind_ok.mp body
        obtain ⟨m, called, body⟩ := ParseRun.bind_ok.mp body
        have called := opened called
        have body := (Straight.pass (x := false) (by simp [Reference.Insts.CoreCmpPartialEqReference.eq, Discriminant.read_discriminant, Reference.read_discriminant]) _).symm.trans body
        obtain ⟨b1, -, body⟩ := ParseRun.bind_ok.mp body
        cases b1 with
        | true =>
          obtain ⟨g1, ref, rfl⟩ := reference_exact (σ := σ) g m .Strong .StrongReference (fun _ => rfl) v (fun g => cont (it', g)) body
          exact ⟨g1, e, rfl, does_one inj ref ⟨_, ⟨o, call, called⟩, .inl rfl⟩, rfl⟩
        | false =>
          obtain ⟨b2, state, body⟩ := ParseRun.bind_ok.mp body
          rcases known (names := names) state with rfl | ⟨rfl, k⟩
          · obtain ⟨g1, ref, rfl⟩ := reference_exact (σ := σ) g m .Strong .StrongReference (fun _ => rfl) v (fun g => cont (it', g)) body
            exact ⟨g1, e, rfl, does_one inj ref ⟨_, ⟨o, call, called⟩, .inl rfl⟩, rfl⟩
          · exact ⟨g, e, rfl, ⟨⟨rfl, rfl, rfl⟩, _, ⟨_, ⟨o, call, called⟩, .inr ⟨k, rfl⟩⟩, fun s h => ⟨s, .cons (es := []) (.inr rfl) .nil, h⟩⟩, (ParseRun.same body).symm⟩
      | Common nm =>
        have body := (Straight.pass (x := true) (by simp [Reference.Insts.CoreCmpPartialEqReference.eq, Discriminant.read_discriminant, Reference.read_discriminant]) _).symm.trans body
        obtain ⟨g1, ref, rfl⟩ := reference_exact (σ := σ) g nm .Common .Common (fun _ => rfl) v (fun g => cont (it', g)) body
        exact ⟨g1, e, rfl, does_one inj ref rfl, rfl⟩
      | _ => exact ⟨g, e, rfl, does_none rfl, (ParseRun.same body).symm⟩) _ rfl run

theorem rising_adds {rs : List Rec} : ∀ {es : List Late} {r} {i : Std.Usize}, Rising r es i.val → Rising r (es ++ rs.map (i, ·)) i.val := by
  induction rs with
  | nil => intro es r i h; simpa using h
  | cons x rs ih => intro es r i h; have := ih (h.add (e := (i, x))); simpa using this

theorem pending_adds {E : alloc.vec.Vec Eager} {rs : List Rec} : ∀ {es : List Late} {r} {i : Std.Usize}, Rising r es i.val → pending E r (es ++ rs.map (i, ·)) i.val = pending E r es i.val ++ rs := by
  induction rs with
  | nil => intro es r i h; simp
  | cons x rs ih =>
    intro es r i h
    have one := ih (Rising.add (e := (i, x)) h)
    rw [pending_add (e := (i, x)) h] at one
    simpa using one

/-- **`extracted` notes the symbols of the member**: its weak references, its other references and common symbols, its definitions. -/
theorem extracted_exact (inj : ∀ a b, num a = num b → a = b) {E : alloc.vec.Vec Eager} {g g' : GroupPasses} {s : Notes} {f : Nat} {symbols : Slice LazySym} {entries : Slice (Option EntryRef)}
    (h : Tells (σ := σ) num E g s f) (run : g.extracted (σ := σ) names lazy v symbols entries rename = ok g') :
    ∃ a b c s', Each (Asks names rename v) symbols.val a ∧ Each (Uses names rename lazy v) (symbols.val.zip entries.val) b ∧ Each (Gives v) symbols.val c ∧
      Runs num (a ++ b ++ c) s s' ∧ Tells (σ := σ) num E g' s' f := by
  obtain ⟨ee, small, notes⟩ := h
  unfold GroupPasses.extracted at run
  obtain ⟨⟨b0, g0⟩, first, run⟩ := ParseRun.bind_ok.mp run
  unfold deferred.GroupPasses.defer_extracted at first
  cases hd : g.deferred with
  | none =>
    rw [hd] at notes first
    cases ParseRun.same first
    have run := (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym)) rfl _).symm.trans run
    obtain ⟨o1, l1, run⟩ := ParseRun.bind_ok.mp run
    obtain ⟨g1, w1, rfl⟩ := note_asks (num := num) (v := v) inj l1
    have run := (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym)) rfl _).symm.trans run
    have run := (Straight.pass (zipped symbols entries) _).symm.trans run
    obtain ⟨o2, l2, run⟩ := ParseRun.bind_ok.mp run
    obtain ⟨g2, w2, rfl⟩ := note_uses (num := num) inj l2
    have run := (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym)) rfl _).symm.trans run
    obtain ⟨o3, l3, run⟩ := ParseRun.bind_ok.mp run
    obtain ⟨g3, w3, rfl⟩ := note_gives (num := num) (v := v) (g := g2) inj l3
    cases ParseRun.same run
    obtain ⟨⟨a1, b1, c1⟩, ra, pa, ha⟩ := does_all w1
    obtain ⟨⟨a2, b2, c2⟩, rb, pb, hb⟩ := does_all w2
    obtain ⟨⟨a3, b3, c3⟩, rc, pc, hc⟩ := does_all w3
    obtain ⟨s1, r1, h1⟩ := ha s notes.2
    obtain ⟨s2, r2, h2⟩ := hb s1 h1
    obtain ⟨s3, r3, h3⟩ := hc s2 h2
    refine ⟨ra, rb, rc, s3, pa, pb, pc, runs_append (runs_append r1 r2) r3, ?_⟩
    have d3 : g3.deferred = none := c3.trans (c2.trans (c1.trans hd))
    exact ⟨a3.trans (a2.trans (a1.trans ee)), small, by rw [show (_ : GroupPasses).deferred = none from d3]; exact ⟨(congrArg UScalar.val (b3.trans (b2.trans b1))).trans notes.1, h3⟩⟩
  | some d =>
    rw [hd] at notes first
    obtain ⟨rfl, up, g1, again, holds⟩ := notes
    have first := (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym)) rfl _).symm.trans first
    obtain ⟨o1, l1, first⟩ := ParseRun.bind_ok.mp first
    obtain ⟨e1, ra, pa, ha⟩ := puts_all (defer_asks l1)
    have first := (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym)) rfl _).symm.trans first
    have first := (Straight.pass (zipped symbols entries) _).symm.trans first
    obtain ⟨o2, l2, first⟩ := ParseRun.bind_ok.mp first
    obtain ⟨e2, rb, pb, hb⟩ := puts_all (defer_uses l2)
    have first := (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym)) rfl _).symm.trans first
    obtain ⟨o3, l3, first⟩ := ParseRun.bind_ok.mp first
    obtain ⟨e3, rc, pc, hc⟩ := puts_all (defer_gives l3)
    cases ParseRun.same first
    cases ParseRun.same run
    obtain ⟨i1, w1⟩ := o1
    obtain ⟨i2, w2⟩ := o2
    obtain ⟨i3, w3⟩ := o3
    dsimp only at e1 e2 e3 ha hb hc
    subst e1; subst e2; subst e3
    have all : w3.val = d.events.val ++ (ra ++ rb ++ rc).map (d.frontier, ·) := by rw [hc, hb, ha]; simp
    obtain ⟨g2, s', new, -, runs, holds'⟩ := replays_exact (σ := σ) inj (ra ++ rb ++ rc) holds
    refine ⟨ra, rb, rc, s', pa, pb, pc, runs, ee, small, rfl, ?_, { g2 with deferred := some ⟨d.frontier, w3⟩ }, ?_, holds'⟩
    · show Rising g.read.val w3.val _
      rw [all]; exact rising_adds up
    · refine replays_wait (σ := σ) (g := g) (g' := g2) ?_ _
      show replays (pending E g.read.val w3.val _) g = _
      rw [all, pending_adds up, replays_append, Straight.pass again]; exact new
#print axioms extracted_exact
end GroupNotes
