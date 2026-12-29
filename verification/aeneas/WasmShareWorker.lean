import WasmReachMembers

/-! One worker of the parallel walk. Threads can take turns in any order: `Contract` says only that a mark stays, and that one call wins it. Each
thing that a worker was the first to mark is settled when it ends, or handed over to another job. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
open bald_wasm_reachability.worker
namespace WasmReach
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a difference.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ]

/-- What can be marked. -/
inductive Node where
  | symbol (r : Ref)
  | code (r : Ref)
  | data (r : Ref)
  | global (r : Ref)
  | tag (r : Ref)

/-- One call that marks `n`. Afterwards, `n` is marked. `b` says whether this call was the first. Marks of other workers can appear at any time. -/
structure Marking {W : Type} (marks won : W → Node → Prop) (sent : W → Ref → Prop) (w w' : W) (n : Node) (b : Bool) : Prop where
  there : marks w' n
  grows : ∀ k, marks w k → marks w' k
  sent : sent w' = sent w
  won : ∀ k, won w' k ↔ won w k ∨ b = true ∧ k = n

/-- **What a worker relies on,** in whatever order threads take turns. `marks` has what is marked in some state of the worker, `won` what this worker was
the first to mark, and `sent` the symbols that it gave to other jobs. -/
structure Contract {W : Type} (inst : Shared W) (res : Ref → Ref) (marks won : W → Node → Prop) (sent : W → Ref → Prop) : Prop where
  resolve : ∀ w r r', inst.resolve w r = ok r' → r' = res r
  symbol : ∀ w r b w', inst.symbol w r = ok (b, w') → Marking marks won sent w w' (.symbol r) b
  code : ∀ w r b w', inst.code w r = ok (b, w') → Marking marks won sent w w' (.code r) b
  data : ∀ w r b w', inst.data w r = ok (b, w') → Marking marks won sent w w' (.data r) b
  global : ∀ w r b w', inst.global w r = ok (b, w') → Marking marks won sent w w' (.global r) b
  tag : ∀ w r b w', inst.tag w r = ok (b, w') → Marking marks won sent w w' (.tag r) b
  split : ∀ w b w', inst.split w = ok (b, w') → (∀ n, marks w n → marks w' n) ∧ sent w' = sent w ∧ won w' = won w
  spawn : ∀ w (batch : Queue) w', inst.spawn w batch = ok w' → (∀ n, marks w n → marks w' n) ∧ won w' = won w ∧ ∀ r, sent w' r ↔ sent w r ∨ r ∈ batch.val

/-- A live definition is in the file. -/
def Alive (objs : List Object) (F : Node → Prop) (i : Std.Usize) : Prop :=
  ∃ r o s, r.1 = i ∧ F (.symbol r) ∧ objs[r.1.val]? = some o ∧ o.symbols.val[r.2.val]? = some s ∧ ¬Undefined s

/-- **What has to follow from a mark.** The definition of a symbol is marked, and all that a function, segment or global references. -/
def Settled (objs : List Object) (res : Ref → Ref) (F : Node → Prop) : Node → Prop
  | .symbol r => ∀ o s, objs[r.1.val]? = some o → o.symbols.val[r.2.val]? = some s → ¬Undefined s → Loose s ∨ match s.kind.val with
    | 0 => ∃ c : Std.Usize, o.imports.val.length+c.val = s.index.val ∧ F (.code (r.1, c))
    | 1 => ∃ c : Std.Usize, c.val = s.index.val ∧ F (.data (r.1, c))
    | 2 => ∃ c : Std.Usize, o.globals.val.length+c.val = s.index.val ∧ F (.global (r.1, c))
    | 4 => ∃ c : Std.Usize, o.tag_imports.val.length+c.val = s.index.val ∧ F (.tag (r.1, c))
    | 5 => True
    | _ => False
  | .code r => Alive objs F r.1 ∧ ∀ o c, objs[r.1.val]? = some o → o.code.val[r.2.val]? = some c → ∀ n ∈ named (relocsOf o c), F (.symbol (res (r.1, n)))
  | .data r => Alive objs F r.1 ∧ ∀ o c, objs[r.1.val]? = some o → o.data.val[r.2.val]? = some c → ∀ n ∈ named (relocsOf o c), F (.symbol (res (r.1, n)))
  | .global r => Alive objs F r.1 ∧ ∀ o c, objs[r.1.val]? = some o → o.defined_globals.val[r.2.val]? = some c →
      ∀ n ∈ named (relocsOf o c), F (.symbol (res (r.1, n)))
  | .tag r => Alive objs F r.1

theorem Settled.mono {objs : List Object} {res : Ref → Ref} {F F' : Node → Prop} (up : ∀ n, F n → F' n) {n : Node} (h : Settled objs res F n) :
    Settled objs res F' n := by
  have alive : ∀ {i}, Alive objs F i → Alive objs F' i := fun ⟨r, o, s, e, h, rest⟩ => ⟨r, o, s, e, up _ h, rest⟩
  cases n with
  | symbol r =>
    intro o s ho hs own
    refine (h o s ho hs own).imp id fun h => ?_
    split at h
    · exact h.imp fun _ h => ⟨h.1, up _ h.2⟩
    · exact h.imp fun _ h => ⟨h.1, up _ h.2⟩
    · exact h.imp fun _ h => ⟨h.1, up _ h.2⟩
    · exact h.imp fun _ h => ⟨h.1, up _ h.2⟩
    · trivial
    · exact h
  | code r => exact ⟨alive h.1, fun o c ho hc n m => up _ (h.2 o c ho hc n m)⟩
  | data r => exact ⟨alive h.1, fun o c ho hc n m => up _ (h.2 o c ho hc n m)⟩
  | global r => exact ⟨alive h.1, fun o c ho hc n m => up _ (h.2 o c ho hc n m)⟩
  | tag r => exact alive h

/-- All that a worker won since it was in state `w` is settled, or on its list, or sent. -/
structure Owed {W : Type} (objs : List Object) (res : Ref → Ref) (marks won : W → Node → Prop) (sent : W → Ref → Prop) (w w' : W)
    (found : List Ref) : Prop where
  grows : ∀ n, marks w n → marks w' n
  sends : ∀ r, sent w r → sent w' r
  listed : ∀ r ∈ found, marks w' (.symbol r)
  gave : ∀ r, sent w' r → sent w r ∨ marks w' (.symbol r)
  all : ∀ n, won w' n → won w n ∨ Settled objs res (marks w') n ∨ ∃ r, n = .symbol r ∧ (r ∈ found ∨ sent w' r)

variable [Calls σ] {W : Type} {inst : Shared W} {res : Ref → Ref} {marks won : W → Node → Prop} {sent : W → Ref → Prop} {objects : Slice Object}

omit [Calls σ] in
/-- One more thing is won, which is settled. -/
theorem Owed.settle {w w1 w2 : W} {found : List Ref} {b : Bool} {n : Node} (h : Owed objects.val res marks won sent w w1 found)
    (m : Marking marks won sent w1 w2 n b) (ok_ : b = true → Settled objects.val res (marks w2) n) : Owed objects.val res marks won sent w w2 found where
  grows k x := m.grows k (h.grows k x)
  sends r x := by rw [m.sent]; exact h.sends r x
  listed r x := m.grows _ (h.listed r x)
  gave r x := (h.gave r (by rw [← m.sent]; exact x)).imp id (m.grows _)
  all k x := by
    rw [m.sent]
    rcases (m.won k).mp x with x | ⟨on, rfl⟩
    · exact (h.all k x).imp id (Or.imp (Settled.mono m.grows) id)
    · exact .inr (.inl (ok_ on))

omit [Foreign σ] [Calls σ] in
theorem empty_range {r : core.ops.range.Range Std.Usize} (h : core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize r = ok true) :
    r.end.val ≤ r.start.val := by
  simp [core.ops.range.Range.is_empty, core.cmp.impls.PartialOrdUsize.lt] at h
  exact h

omit [Calls σ] in
/-- A chunk without relocations names nothing. -/
theorem nothing_named {o : Object} {c : Chunk} (e : c.relocs.end.val ≤ c.relocs.start.val) : named (relocsOf o c) = [] := by
  suffices ∀ r, bald_wasm_object.object.Object.relocs o c = ok r → records r = [] by
    unfold relocsOf
    split
    next r h =>
      have := this r (Result.match.isOk.mp h)
      simp [this, named]
    next => rfl
  intro r h
  unfold bald_wasm_object.object.Object.relocs at h
  obtain ⟨r1, h1, h⟩ := bound h
  have h1 : r1 = c.relocs := by
    simp [core.ops.range.CloneRange.clone] at h1; exact h1.symm
  subst h1
  generalize c.relocs = rel at e h
  obtain ⟨a, b⟩ := rel
  dsimp only at e
  have none_ : ∀ {α : Type} (l : List α), l.slice a.val b.val = [] := fun l => by simp [List.slice]; omega
  unfold bald_wasm_object.object.relocations.Relocations.slice at h
  split at h
  all_goals
    obtain ⟨r2, h2, h⟩ := bound h
    cases ok_inj h
    obtain ⟨s, hs, h2⟩ := bound h2
    cases ok_inj h2
    simp [records, range_get hs, none_]

omit [Calls σ] in
theorem literal_ok {o : Object} {s : Symbol} (h : literal o s = ok true) :
    s.kind.val = 1 ∧ ¬Undefined s ∧ ∃ c : Chunk, o.data.val[s.index.val]? = some c ∧ named (relocsOf o c) = [] := by
  unfold literal at h
  split at h
  swap
  · cases ok_inj h
  next kind =>
  have kind : s.kind.val = 1 := by rw [kind]; rfl
  obtain ⟨b, h1, h⟩ := bound h
  split at h
  · cases ok_inj h
  next own =>
  obtain ⟨b1, h2, h⟩ := bound h
  split at h
  · cases ok_inj h
  obtain ⟨b2, h3, h⟩ := bound h
  split at h
  · cases ok_inj h
  obtain ⟨b3, h4, h⟩ := bound h
  split at h
  · cases ok_inj h
  obtain ⟨i, hi, h⟩ := bound h
  obtain ⟨c, hc, h⟩ := bound h
  have hc := vec_ok hc
  rw [show i.val = s.index.val by rw [← ok_inj hi]; exact size_ok _] at hc
  exact ⟨kind, mt (undefined_ok h1).mpr own, c, hc, nothing_named (empty_range h)⟩

omit [Calls σ] in
/-- **A symbol is marked,** and if this worker was the first to do so, it is on the list. -/
theorem enqueue_ok (c : Contract inst res marks won sent) {w w1 w2 : W} {r : Ref} {found found' : Queue}
    (h : Owed objects.val res marks won sent w w1 found.val) (run : enqueue inst w1 objects r found = ok (w2, found')) :
    Owed objects.val res marks won sent w w2 found'.val ∧ marks w2 (.symbol (res r)) ∧ (∀ x ∈ found.val, x ∈ found'.val) ∧
      (∀ n, marks w1 n → marks w2 n) ∧ sent w2 = sent w1 := by
  unfold enqueue at run
  obtain ⟨r1, h1, run⟩ := bound run
  cases c.resolve _ _ _ h1
  obtain ⟨⟨b, w3⟩, h2, run⟩ := bound run
  have one := c.symbol _ _ _ _ h2
  simp only [uncurry] at run
  split at run
  swap
  next no =>
    cases ok_inj run
    exact ⟨h.settle one fun e => (no e).elim, one.there, fun _ m => m, one.grows, one.sent⟩
  next first =>
  obtain ⟨o, ho, run⟩ := bound run
  have ho := index_ok ho
  obtain ⟨s, hs, run⟩ := bound run
  have hs := vec_ok hs
  obtain ⟨b1, hl, run⟩ := bound run
  split at run
  next yes =>
    subst yes
    obtain ⟨kind, own, ch, hc, none_⟩ := literal_ok hl
    obtain ⟨i2, hi, run⟩ := bound run
    have hi : i2.val = s.index.val := by rw [← ok_inj hi]; exact size_ok _
    obtain ⟨⟨b2, w4⟩, hd, run⟩ := bound run
    have two := c.data _ _ _ _ hd
    cases ok_inj run
    have there := two.grows _ one.there
    -- The segment is marked after the symbol, so the symbol is settled only then.
    have both : Owed objects.val res marks won sent w w2 found.val := by
      refine ⟨fun k x => two.grows k (one.grows k (h.grows k x)), fun x m => by rw [two.sent, one.sent]; exact h.sends x m,
        fun x m => two.grows _ (one.grows _ (h.listed x m)),
        fun x m => (h.gave x (by rw [← one.sent, ← two.sent]; exact m)).imp id fun m => two.grows _ (one.grows _ m), fun n m => ?_⟩
      rw [two.sent, one.sent]
      rcases (two.won n).mp m with m | ⟨_, rfl⟩
      · rcases (one.won n).mp m with m | ⟨_, rfl⟩
        · exact (h.all n m).imp id (Or.imp (Settled.mono fun k x => two.grows k (one.grows k x)) id)
        · refine .inr (.inl fun o' s' ho' hs' _ => ?_)
          cases Option.some.inj (ho'.symm.trans ho)
          cases Option.some.inj (hs'.symm.trans hs)
          exact .inr (by rw [kind]; exact ⟨i2, hi, two.there⟩)
      · refine .inr (.inl ⟨⟨res _, _, _, rfl, there, ho, hs, own⟩, fun o' c' ho' hc' => ?_⟩)
        cases Option.some.inj (ho'.symm.trans ho)
        rw [hi] at hc'
        cases Option.some.inj (hc'.symm.trans hc)
        rw [none_]; simp
    exact ⟨both, there, fun _ m => m, fun k x => two.grows k (one.grows k x), two.sent.trans one.sent⟩
  next =>
    obtain ⟨found1, hp, run⟩ := bound run
    have hp := push_ok hp
    cases ok_inj run
    refine ⟨⟨fun k x => one.grows k (h.grows k x), fun x m => by rw [one.sent]; exact h.sends x m, fun x m => ?_,
      fun x m => (h.gave x (by rw [← one.sent]; exact m)).imp id (one.grows _), fun n m => ?_⟩, one.there,
      fun x m => by rw [hp]; exact List.mem_append_left _ m, one.grows, one.sent⟩
    · rw [hp, List.mem_append, List.mem_singleton] at m
      rcases m with m | rfl
      · exact one.grows _ (h.listed x m)
      · exact one.there
    · rw [one.sent, hp]
      rcases (one.won n).mp m with m | ⟨_, rfl⟩
      · exact (h.all n m).imp id (Or.imp (Settled.mono one.grows) fun ⟨x, e, m⟩ => ⟨x, e, m.imp (List.mem_append_left _) id⟩)
      · exact .inr (.inr ⟨_, rfl, .inl (by simp)⟩)

omit [Calls σ] in
/-- All that a chunk references is marked. -/
theorem enqueue_relocs_ok (c : Contract inst res marks won sent) {w w1 w2 : W} {o : Object} {oi : Std.Usize} {ch : Chunk}
    {found found' : Queue} (h : Owed objects.val res marks won sent w w1 found.val) (run : enqueue_relocs inst w1 objects o oi ch found = ok (w2, found')) :
    Owed objects.val res marks won sent w w2 found'.val ∧ (∀ n ∈ named (relocsOf o ch), marks w2 (.symbol (res (oi, n)))) ∧ (∀ x ∈ found.val, x ∈ found'.val) ∧
      ∀ n, marks w1 n → marks w2 n := by
  unfold enqueue_relocs at run
  obtain ⟨r, hr, run⟩ := bound run
  obtain ⟨it, hi, run⟩ := bound run
  have same : relocsOf o ch = records it := by
    unfold bald_wasm_object.object.relocations.Relocs.Insts.CoreIterTraitsCollectIntoIteratorRelocIter.into_iter at hi
    rw [relocsOf, hr, ← ok_inj hi]
    simp
  rw [same]
  unfold enqueue_relocs_loop at run
  refine PartialLoop.returns (fun x : W × Queue × _ => Owed objects.val res marks won sent w x.1 x.2.1.val ∧ (∀ x' ∈ found.val, x' ∈ x.2.1.val) ∧
      (∀ n ∈ named (records it), marks x.1 (.symbol (res (oi, n))) ∨ n ∈ named (records x.2.2)) ∧ ∀ n, marks w1 n → marks x.1 n)
    (fun y => Owed objects.val res marks won sent w y.1 y.2.val ∧ (∀ n ∈ named (records it), marks y.1 (.symbol (res (oi, n)))) ∧ (∀ x ∈ found.val, x ∈ y.2.val) ∧
      ∀ n, marks w1 n → marks y.1 n) ?_ ⟨h, fun _ m => m, fun _ m => .inr m, fun _ m => m⟩ run
  rintro ⟨w3, q1, it1⟩ x ⟨h, keep, left, grow⟩ step
  dsimp only at h keep left grow step
  unfold enqueue_relocs_loop.body at step
  obtain ⟨⟨o1, it2⟩, hn, step⟩ := bound step
  rcases next_ok hn with ⟨rfl, e⟩ | ⟨r1, rfl, e⟩
  · cases ok_inj step
    exact ⟨h, fun n m => (left n m).resolve_right (by rw [e]; simp [named]), keep, grow⟩
  rw [e] at left
  simp only [uncurry] at step
  split at step <;> rename_i nine
  · have nine : r1.kind.val ≠ 9 := fun e => by
      have : r1.kind = 9#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl)
      simp [this] at nine
    obtain ⟨i, hs, step⟩ := bound step
    have hi := symbol_index_ok hs
    by_cases six : r1.kind.val = 6
    · rw [ite_eq_left six] at hi
      subst hi
      cases ok_inj step
      exact ⟨h, keep, fun n m => (left n m).imp id fun m => by simpa [named, six] using m, grow⟩
    · rw [ite_eq_right six] at hi
      subst hi
      dsimp only [lift] at step
      simp only [bind_ok] at step
      obtain ⟨⟨w4, q2⟩, hq, step⟩ := bound step
      cases ok_inj step
      obtain ⟨h, now, up, more, _⟩ := enqueue_ok c h hq
      refine ⟨h, fun x m => up x (keep x m), fun n m => ?_, fun n m => more n (grow n m)⟩
      rcases left n m with m | m
      · exact .inl (more _ m)
      · simp only [named, List.filterMap_cons, nine, six, or_self, ite_false, List.mem_cons] at m
        rcases m with rfl | m
        · exact .inl now
        · exact .inr m
  · have nine : r1.kind.val = 9 := by simpa using nine
    cases ok_inj step
    exact ⟨h, keep, fun n m => (left n m).imp id fun m => by simpa only [named, List.filterMap_cons, nine, true_or, ite_true] using m, grow⟩

/-- The initializer of a global only adds to the list. -/
theorem enqueue_initializer_ok (c : Contract inst res marks won sent) {w w1 w2 : W} {o : Object} {oi gi : Std.Usize}
    {found found' : Queue} {b} (h : Owed objects.val res marks won sent w w1 found.val) (run : enqueue_initializer inst w1 objects o oi gi found = ok (b, w2, found')) :
    Owed objects.val res marks won sent w w2 found'.val ∧ ∀ x ∈ found.val, x ∈ found'.val := by
  unfold enqueue_initializer at run
  obtain ⟨v, _, run⟩ := bound run
  obtain ⟨it, _, run⟩ := bound run
  unfold enqueue_initializer_loop at run
  refine PartialLoop.returns (fun x : _ × W × Queue => Owed objects.val res marks won sent w x.2.1 x.2.2.val ∧ ∀ y ∈ found.val, y ∈ x.2.2.val)
    (fun y => Owed objects.val res marks won sent w y.2.1 y.2.2.val ∧ ∀ x ∈ found.val, x ∈ y.2.2.val) ?_ ⟨h, fun _ m => m⟩ run
  rintro ⟨it1, w4, q1⟩ x ⟨h, keep⟩ step
  dsimp only at h keep step
  unfold enqueue_initializer_loop.body at step
  obtain ⟨⟨o1, it2⟩, _, step⟩ := bound step
  cases o1 with
  | none => cases ok_inj step; exact ⟨h, keep⟩
  | some reference =>
    simp only [uncurry] at step
    split at step
    · obtain ⟨r1, _, step⟩ := bound step
      cases r1 with
      | Ok symbol =>
        obtain ⟨⟨w5, q2⟩, hq, step⟩ := bound step
        cases ok_inj step
        obtain ⟨h, _, up, _⟩ := enqueue_ok c h hq
        exact ⟨h, fun x m => up x (keep x m)⟩
      | Err e => cases ok_inj step; exact ⟨h, keep⟩
    · cases ok_inj step; exact ⟨h, keep⟩

omit [Calls σ] in
theorem Owed.base {w : W} {found : List Ref} (listed : ∀ r ∈ found, marks w (.symbol r)) : Owed objects.val res marks won sent w w found :=
  ⟨fun _ h => h, fun _ h => h, listed, fun _ h => .inl h, fun _ h => .inl h⟩

omit [Calls σ] in
/-- One thing is won, and what follows from it is done in the steps after that. -/
theorem Owed.trans {w w1 w2 w3 : W} {found found' : List Ref} {b : Bool} {n : Node} (h : Owed objects.val res marks won sent w w1 found)
    (m : Marking marks won sent w1 w2 n b) (h' : Owed objects.val res marks won sent w2 w3 found') (up : ∀ x ∈ found, x ∈ found')
    (ok_ : b = true → Settled objects.val res (marks w3) n) : Owed objects.val res marks won sent w w3 found' where
  grows k x := h'.grows k (m.grows k (h.grows k x))
  sends r x := h'.sends r (by rw [m.sent]; exact h.sends r x)
  listed := h'.listed
  gave r x := (h'.gave r x).elim (fun x => (h.gave r (by rw [← m.sent]; exact x)).imp id fun x => h'.grows _ (m.grows _ x)) .inr
  all k x := by
    rcases h'.all k x with x | x
    · rcases (m.won k).mp x with x | ⟨on, rfl⟩
      · exact (h.all k x).imp id (Or.imp (Settled.mono fun k x => h'.grows k (m.grows k x))
          fun ⟨r, e, x⟩ => ⟨r, e, x.imp (up r) fun x => h'.sends r (by rw [m.sent]; exact x)⟩)
      · exact .inr (.inl (ok_ on))
    · exact .inr x

/-- **A symbol on the list is settled by `expand`,** unless it fails. -/
theorem expand_share_ok (c : Contract inst res marks won sent) (numbered : ∀ o ∈ objects.val, Numbered o) {w w1 w2 : W} {r : Ref} {found found' : Queue}
    (h : Owed objects.val res marks won sent w w1 found.val) (there : marks w1 (.symbol r)) (run : expand inst w1 objects r found = ok (true, w2, found')) :
    Owed objects.val res marks won sent w w2 found'.val ∧ Settled objects.val res (marks w2) (.symbol r) ∧ ∀ n, marks w1 n → marks w2 n := by
  unfold expand at run
  obtain ⟨o, ho, run⟩ := bound run
  have ho := index_ok ho
  obtain ⟨s, hs, run⟩ := bound run
  have hs := vec_ok hs
  obtain ⟨b, h1, run⟩ := bound run
  have unique : ∀ {o' s'}, objects.val[r.1.val]? = some o' → o'.symbols.val[r.2.val]? = some s' → o' = o ∧ s' = s := by
    intro o' s' ho' hs'
    cases Option.some.inj (ho'.symm.trans ho)
    exact ⟨rfl, Option.some.inj (hs'.symm.trans hs)⟩
  split at run
  next u =>
    cases ok_inj run
    refine ⟨h, fun o' s' ho' hs' own => ?_, fun _ m => m⟩
    obtain ⟨rfl, rfl⟩ := unique ho' hs'
    exact (own ((undefined_ok h1).mp u)).elim
  next own =>
  have own := mt (undefined_ok h1).mpr own
  have lives : ∀ {w3}, (∀ n, marks w1 n → marks w3 n) → Alive objects.val (marks w3) r.1 := fun up => ⟨r, o, s, rfl, up _ there, ho, hs, own⟩
  obtain ⟨b1, _, run⟩ := bound run
  split at run
  · have := ok_inj run; simp at this
  obtain ⟨b2, h2, run⟩ := bound run
  have loose : Loose s → ∀ F, Settled objects.val res F (.symbol r) := by
    intro l _ o' s' ho' hs' _
    obtain ⟨rfl, rfl⟩ := unique ho' hs'
    exact .inl l
  split at run
  next l => cases ok_inj run; exact ⟨h, loose (.inl ((common_ok h2).mp l)) _, fun _ m => m⟩
  next c2 =>
  obtain ⟨b3, h3, run⟩ := bound run
  split at run
  next l => cases ok_inj run; exact ⟨h, loose (.inr ((absolute_ok h3).mp l)) _, fun _ m => m⟩
  next c3 =>
  have tight : ¬Loose s := by
    rintro (e | e)
    · exact c2 ((common_ok h2).mpr e)
    · exact c3 ((absolute_ok h3).mpr e)
  have numbers := numbered o (List.mem_of_getElem? ho) s (List.mem_of_getElem? hs) own
  have tags := numbers.1
  have numbers := numbers.2 tight
  split at run
  next kind =>
    have kind : s.kind.val = 0 := by rw [kind]; rfl
    obtain ⟨i, hi, run⟩ := bound run
    obtain ⟨ci, hc, run⟩ := bound run
    have place := own_index (imports := o.imports.val) (n := alloc.vec.Vec.len o.imports) (by simp) (numbers.1 kind) hi
      (by first | exact .inl hc | exact .inr hc)
    obtain ⟨⟨b4, w3⟩, h4, run⟩ := bound run
    have one := c.code _ _ _ _ h4
    have settled : Settled objects.val res (marks w3) (.symbol r) := by
      intro o' s' ho' hs' _
      obtain ⟨rfl, rfl⟩ := unique ho' hs'
      exact .inr (by rw [kind]; exact ⟨ci, place, one.there⟩)
    simp only [uncurry] at run
    split at run
    swap
    next no => cases ok_inj run; exact ⟨h.settle one fun e => (no e).elim, settled, one.grows⟩
    next =>
    obtain ⟨ch, hx, run⟩ := bound run
    have hx := vec_ok hx
    obtain ⟨⟨w4, q⟩, hq, run⟩ := bound run
    cases ok_inj run
    obtain ⟨after, all, up, more⟩ := enqueue_relocs_ok c (.base fun x m => one.grows _ (h.listed x m)) hq
    have grows : ∀ n, marks w1 n → marks w2 n := fun n m => more n (one.grows n m)
    refine ⟨h.trans one after up fun _ => ⟨lives grows, fun o' c' ho' hc' n mem => ?_⟩, settled.mono more, grows⟩
    cases Option.some.inj (ho'.symm.trans ho)
    cases Option.some.inj (hc'.symm.trans hx)
    exact all n mem
  next kind =>
    have kind : s.kind.val = 1 := by rw [kind]; rfl
    obtain ⟨ci, hi, run⟩ := bound run
    have place : ci.val = s.index.val := by rw [← ok_inj hi]; exact size_ok _
    obtain ⟨⟨b4, w3⟩, h4, run⟩ := bound run
    have one := c.data _ _ _ _ h4
    have settled : Settled objects.val res (marks w3) (.symbol r) := by
      intro o' s' ho' hs' _
      obtain ⟨rfl, rfl⟩ := unique ho' hs'
      exact .inr (by rw [kind]; exact ⟨ci, place, one.there⟩)
    simp only [uncurry] at run
    split at run
    swap
    next no => cases ok_inj run; exact ⟨h.settle one fun e => (no e).elim, settled, one.grows⟩
    next =>
    obtain ⟨ch, hx, run⟩ := bound run
    have hx := vec_ok hx
    obtain ⟨⟨w4, q⟩, hq, run⟩ := bound run
    cases ok_inj run
    obtain ⟨after, all, up, more⟩ := enqueue_relocs_ok c (.base fun x m => one.grows _ (h.listed x m)) hq
    have grows : ∀ n, marks w1 n → marks w2 n := fun n m => more n (one.grows n m)
    refine ⟨h.trans one after up fun _ => ⟨lives grows, fun o' c' ho' hc' n mem => ?_⟩, settled.mono more, grows⟩
    cases Option.some.inj (ho'.symm.trans ho)
    cases Option.some.inj (hc'.symm.trans hx)
    exact all n mem
  next kind =>
    have kind : s.kind.val = 2 := by rw [kind]; rfl
    obtain ⟨i, hi, run⟩ := bound run
    obtain ⟨ci, hc, run⟩ := bound run
    have place := own_index (imports := o.globals.val) (n := alloc.vec.Vec.len o.globals) (by simp) (numbers.2 kind) hi
      (by first | exact .inl hc | exact .inr hc)
    obtain ⟨⟨b4, w3⟩, h4, run⟩ := bound run
    have one := c.global _ _ _ _ h4
    have settled : Settled objects.val res (marks w3) (.symbol r) := by
      intro o' s' ho' hs' _
      obtain ⟨rfl, rfl⟩ := unique ho' hs'
      exact .inr (by rw [kind]; exact ⟨ci, place, one.there⟩)
    simp only [uncurry] at run
    split at run
    swap
    next no => cases ok_inj run; exact ⟨h.settle one fun e => (no e).elim, settled, one.grows⟩
    next =>
    obtain ⟨⟨b5, w4, q1⟩, h5, run⟩ := bound run
    cases b5 with
    | false => have := ok_inj run; simp at this
    | true =>
    replace run : (do
      let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Chunk) o.defined_globals ci
      let (w5, q2) ← enqueue_relocs inst w4 objects o r.1 c q1
      ok (true, w5, q2)) = ok (true, w2, found') := run
    obtain ⟨ch, hx, run⟩ := bound run
    have hx := vec_ok hx
    obtain ⟨⟨w5, q⟩, hq, run⟩ := bound run
    cases ok_inj run
    obtain ⟨first, up1⟩ := enqueue_initializer_ok c (.base fun x m => one.grows _ (h.listed x m)) h5
    obtain ⟨after, all, up, _⟩ := enqueue_relocs_ok c first hq
    have more := after.grows
    have grows : ∀ n, marks w1 n → marks w2 n := fun n m => more n (one.grows n m)
    have up : ∀ x ∈ found.val, x ∈ found'.val := fun x m => up x (up1 x m)
    refine ⟨h.trans one after up fun _ => ⟨lives grows, fun o' c' ho' hc' n mem => ?_⟩, settled.mono more, grows⟩
    cases Option.some.inj (ho'.symm.trans ho)
    cases Option.some.inj (hc'.symm.trans hx)
    exact all n mem
  next kind =>
    have kind : s.kind.val = 4 := by rw [kind]; rfl
    obtain ⟨i, hi, run⟩ := bound run
    obtain ⟨ci, hc, run⟩ := bound run
    have place := own_index (imports := o.tag_imports.val) (n := alloc.vec.Vec.len o.tag_imports) (by simp) (tags kind) hi
      (by first | exact .inl hc | exact .inr hc)
    obtain ⟨⟨b4, w3⟩, h4, run⟩ := bound run
    have one := c.tag _ _ _ _ h4
    cases ok_inj run
    refine ⟨h.settle one fun _ => lives one.grows, fun o' s' ho' hs' _ => ?_, one.grows⟩
    obtain ⟨rfl, rfl⟩ := unique ho' hs'
    exact .inr (by rw [kind]; exact ⟨ci, place, one.there⟩)
  next kind =>
    have kind : s.kind.val = 5 := by rw [kind]; rfl
    cases ok_inj run
    refine ⟨h, fun o' s' ho' hs' _ => ?_, fun _ m => m⟩
    obtain ⟨rfl, rfl⟩ := unique ho' hs'
    exact .inr (by rw [kind]; trivial)
  next => have := ok_inj run; simp at this

theorem expand_batch_ok (c : Contract inst res marks won sent) (numbered : ∀ o ∈ objects.val, Numbered o) {w w1 w2 : W} {batch : Slice Ref}
    {found found' : Queue} (h : Owed objects.val res marks won sent w w1 found.val) (there : ∀ r ∈ batch.val, marks w1 (.symbol r))
    (run : expand_batch inst w1 objects batch found = ok (true, w2, found')) :
    Owed objects.val res marks won sent w w2 found'.val ∧ ∀ r ∈ batch.val, Settled objects.val res (marks w2) (.symbol r) := by
  unfold expand_batch at run
  obtain ⟨b, _, run⟩ := bound run
  split at run
  · have := ok_inj run; simp at this
  obtain ⟨it, hi, run⟩ := bound run
  cases ok_inj hi
  obtain ⟨⟨w3, q3, o3⟩, run, last⟩ := bound run
  unfold expand_batch_loop at run
  have post := PartialLoop.returns (fun x : core.slice.iter.Iter Ref × W × Queue => x.1.slice.val = batch.val ∧ Owed objects.val res marks won sent w x.2.1 x.2.2.val ∧
      (∀ j r, j < x.1.i → batch.val[j]? = some r → Settled objects.val res (marks x.2.1) (.symbol r)) ∧ ∀ n, marks w1 n → marks x.2.1 n)
    (fun y => y.2.2 ≠ some true ∧ (y.2.2 = none → Owed objects.val res marks won sent w y.1 y.2.1.val ∧ ∀ r ∈ batch.val, Settled objects.val res (marks y.1) (.symbol r))) ?_
    ⟨rfl, h, fun _ _ lt => (Nat.not_lt_zero _ lt).elim, fun _ m => m⟩ run
  · cases o3 with
    | none => cases ok_inj last; exact post.2 rfl
    | some b1 =>
      have := ok_inj last
      simp only [Prod.mk.injEq] at this
      exact (post.1 (by rw [this.1])).elim
  rintro ⟨it, w4, q1⟩ x ⟨same, h, past, grow⟩ step
  dsimp only at same h past grow step
  unfold expand_batch_loop.body at step
  obtain ⟨⟨o4, it1⟩, hn, step⟩ := bound step
  obtain ⟨at_, next⟩ := next_slice hn
  rw [same] at at_
  cases o4 with
  | none =>
    cases ok_inj step
    refine ⟨nofun, fun _ => ⟨h, fun r m => ?_⟩⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem m
    exact past j r (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 (List.getElem?_eq_none_iff.mp at_)) hj
  | some r =>
    cases next (by simp)
    simp only [uncurry] at step
    obtain ⟨⟨b1, w5, q2⟩, he, step⟩ := bound step
    cases b1 with
    | true =>
      cases ok_inj step
      obtain ⟨h, done, more⟩ := expand_share_ok c numbered h (grow _ (there r (List.mem_of_getElem? at_))) he
      refine ⟨same, h, fun j r' lt hj => ?_, fun n m => more n (grow n m)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact (past j r' lt hj).mono more
      · cases Option.some.inj (hj.symm.trans at_); exact done
    | false => cases ok_inj step; exact ⟨by simp, nofun⟩

omit [Calls σ] in
/-- Work that goes to other jobs is owed by them. -/
theorem hand_over_ok (c : Contract inst res marks won sent) {w w1 w2 : W} {found found' : Queue} (h : Owed objects.val res marks won sent w w1 found.val)
    (run : work_loop0_loop0 inst w1 found = ok (w2, found')) : Owed objects.val res marks won sent w w2 found'.val ∧ ∀ n, marks w1 n → marks w2 n := by
  unfold work_loop0_loop0 at run
  refine PartialLoop.returns (fun x : W × Queue => Owed objects.val res marks won sent w x.1 x.2.val ∧ ∀ n, marks w1 n → marks x.1 n)
    (fun y => Owed objects.val res marks won sent w y.1 y.2.val ∧ ∀ n, marks w1 n → marks y.1 n) ?_ ⟨h, fun _ m => m⟩ run
  rintro ⟨w3, q⟩ x ⟨h, before⟩ step
  dsimp only at h before step
  unfold work_loop0_loop0.body at step
  dsimp only at step
  split at step
  swap
  · cases ok_inj step; exact ⟨h, before⟩
  obtain ⟨⟨b, w4⟩, hs, step⟩ := bound step
  obtain ⟨grow, same, still⟩ := c.split _ _ _ hs
  have h : Owed objects.val res marks won sent w w4 q.val := ⟨fun n m => grow n (h.grows n m), fun r m => by rw [same]; exact h.sends r m, fun r m => grow _ (h.listed r m),
    fun r m => (h.gave r (by rw [← same]; exact m)).imp id (grow _),
    fun n m => by rw [same]; exact (h.all n (by rw [← still]; exact m)).imp id (Or.imp (Settled.mono grow) id)⟩
  have before : ∀ n, marks w1 n → marks w4 n := fun n m => grow n (before n m)
  simp only [uncurry] at step
  split at step
  swap
  · cases ok_inj step; exact ⟨h, before⟩
  obtain ⟨i2, _, step⟩ := bound step
  obtain ⟨⟨tail, kept⟩, hv, step⟩ := bound step
  obtain ⟨w5, hw, step⟩ := bound step
  cases ok_inj step
  obtain ⟨grow, won_, sent_⟩ := c.spawn _ _ _ hw
  have parts : ∀ r, r ∈ q.val ↔ r ∈ kept.val ∨ r ∈ tail.val := by
    unfold alloc.vec.Vec.split_off at hv
    split at hv
    · have := ok_inj hv
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      intro r
      simp only [alloc.vec.Vec.from_val]
      rw [← List.mem_append, List.take_append_drop]
    · simp at hv
  refine ⟨?_, fun n m => grow n (before n m)⟩
  refine ⟨fun n m => grow n (h.grows n m), fun r m => (sent_ r).mpr (.inl (h.sends r m)), fun r m => grow _ (h.listed r ((parts r).mpr (.inl m))), fun r m => ?_, fun n m => ?_⟩
  · rcases (sent_ r).mp m with m | m
    · exact (h.gave r m).imp id (grow _)
    · exact .inr (grow _ (h.listed r ((parts r).mpr (.inr m))))
  · refine (h.all n (by rw [← won_]; exact m)).imp id (Or.imp (Settled.mono grow) fun ⟨r, e, m⟩ => ⟨r, e, ?_⟩)
    rcases m with m | m
    · exact ((parts r).mp m).imp id fun m => (sent_ r).mpr (.inr m)
    · exact .inr ((sent_ r).mpr (.inl m))

/-- **A worker that ends without a failure has settled its batch,** and everything that it won, except what it gave to other jobs. -/
theorem work_exact (c : Contract inst res marks won sent) (numbered : ∀ o ∈ objects.val, Numbered o) {w w' : W} {batch : Queue}
    (there : ∀ r ∈ batch.val, marks w (.symbol r)) (run : work inst w objects batch = ok (true, w')) :
    (∀ r ∈ batch.val, Settled objects.val res (marks w') (.symbol r)) ∧ Owed objects.val res marks won sent w w' [] := by
  unfold work work_loop0 at run
  refine PartialLoop.returns (fun x : W × Queue × Queue => x.2.2.val = [] ∧ Owed objects.val res marks won sent w x.1 x.2.1.val ∧
      ∀ r ∈ batch.val, Settled objects.val res (marks x.1) (.symbol r) ∨ r ∈ x.2.1.val)
    (fun y => y.1 = true → (∀ r ∈ batch.val, Settled objects.val res (marks y.2) (.symbol r)) ∧ Owed objects.val res marks won sent w y.2 []) ?_
    ⟨by simp, .base there, fun _ m => .inr m⟩ run rfl
  rintro ⟨w1, batch1, found⟩ x ⟨empty, h, left⟩ step
  dsimp only at empty h left step
  unfold work_loop0.body at step
  obtain ⟨⟨b, w2, q⟩, he, step⟩ := bound step
  simp only [uncurry] at step
  split at step
  swap
  next no => cases ok_inj step; exact nofun
  next yes =>
  subst yes
  obtain ⟨after, settled⟩ := expand_batch_ok (found := found) c numbered (.base (by rw [empty]; simp)) (by simpa [alloc.vec.Vec.deref] using h.listed) he
  have settled : ∀ r ∈ batch1.val, Settled objects.val res (marks w2) (.symbol r) := by simpa [alloc.vec.Vec.deref] using settled
  have done : ∀ r ∈ batch.val, Settled objects.val res (marks w2) (.symbol r) := fun r m => (left r m).elim (Settled.mono after.grows) (settled r)
  have h : Owed objects.val res marks won sent w w2 q.val := by
    refine ⟨fun n m => after.grows n (h.grows n m), fun r m => after.sends r (h.sends r m), after.listed,
      fun r m => (after.gave r m).elim (fun m => (h.gave r m).imp id (after.grows _)) .inr, fun n m => ?_⟩
    rcases after.all n m with m | m
    · rcases h.all n m with m | m | ⟨r, rfl, m | m⟩
      · exact .inl m
      · exact .inr (.inl (m.mono after.grows))
      · exact .inr (.inl (settled r m))
      · exact .inr (.inr ⟨r, rfl, .inr (after.sends r m)⟩)
    · exact .inr m
  obtain ⟨b1, hb, step⟩ := bound step
  split at step
  next last =>
    subst last
    cases ok_inj step
    have none_ : q.val = [] := by simpa [alloc.vec.Vec.is_empty] using hb
    rw [none_] at h
    exact fun _ => ⟨done, h⟩
  next =>
    obtain ⟨⟨w3, q1⟩, hg, step⟩ := bound step
    obtain ⟨q2, hc, step⟩ := bound step
    cases ok_inj step
    obtain ⟨_, run', none_⟩ := Straight.result (alloc.vec.Vec.clear_spec _)
    cases ok_inj (hc.symm.trans run')
    obtain ⟨h, grow⟩ := hand_over_ok c h hg
    exact ⟨none_, h, fun r m => .inl ((done r m).mono grow)⟩

#print axioms work_exact
end WasmReach
