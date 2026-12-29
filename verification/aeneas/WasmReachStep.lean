import WasmReachMarks

/-! One step of the walk: a live symbol has its definition marked, and what a newly marked function or segment references is queued. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReach
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a difference.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Marks := reach.Marks

/-- A symbol that the object only refers to. -/
def Undefined (s : Symbol) : Prop := s.flags.val &&& 0x10 ≠ 0

/-- One that has no function, segment, global or tag behind it. -/
def Loose (s : Symbol) : Prop := s.flags.val &&& 3 = 3 ∨ s.flags.val &&& 0x200 ≠ 0

/-- What `s`, a symbol of object `oi`, defines is marked. Functions, globals and tags are counted without imports. -/
def Defined (m : Marks) (o : Object) (oi : Std.Usize) (s : Symbol) : Prop :=
  Loose s ∨ match s.kind.val with
    | 0 => ∃ c : Std.Usize, o.imports.val.length+c.val = s.index.val ∧ held m.code (oi, c)
    | 1 => ∃ c : Std.Usize, c.val = s.index.val ∧ held m.data (oi, c)
    | 2 => ∃ c : Std.Usize, o.globals.val.length+c.val = s.index.val ∧ Marked.has m.globals (oi, c)
    | 4 => ∃ c : Std.Usize, o.tag_imports.val.length+c.val = s.index.val ∧ Marked.has m.tags (oi, c)
    | 5 => True
    | _ => False

/-- An object's definitions have numbers after those of its imports. That is for the reader of objects to prove. -/
def Numbered (o : Object) : Prop := ∀ s ∈ o.symbols.val, ¬Undefined s →
  (s.kind.val = 4 → o.tag_imports.val.length ≤ s.index.val) ∧ (¬Loose s →
    (s.kind.val = 0 → o.imports.val.length ≤ s.index.val) ∧ (s.kind.val = 2 → o.globals.val.length ≤ s.index.val))

/-- Marks only become more. -/
structure Le (m m' : Marks) : Prop where
  symbols : ∀ r, held m.symbols r → held m'.symbols r
  code : ∀ r, held m.code r → held m'.code r
  data : ∀ r, held m.data r → held m'.data r
  globals : ∀ r, Marked.has m.globals r → Marked.has m'.globals r
  tags : ∀ r, Marked.has m.tags r → Marked.has m'.tags r

structure Sound (m : Marks) : Prop where
  symbols : Good m.symbols
  code : Good m.code
  data : Good m.data

theorem Le.refl (m : Marks) : Le m m := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

omit [Calls σ] in
theorem Defined.le {m m' : Marks} (le : Le m m') {o oi s} (h : Defined m o oi s) : Defined m' o oi s := by
  refine h.imp id fun h => ?_
  split at h
  · exact h.imp fun _ h => ⟨h.1, le.code _ h.2⟩
  · exact h.imp fun _ h => ⟨h.1, le.data _ h.2⟩
  · exact h.imp fun _ h => ⟨h.1, le.globals _ h.2⟩
  · exact h.imp fun _ h => ⟨h.1, le.tags _ h.2⟩
  · trivial
  · exact h

theorem minus_ok {a b c : Std.Usize} (le : b.val ≤ a.val) (h : a - b = ok c) : c.val = a.val-b.val := by
  obtain ⟨z, one, _, val⟩ := Straight.minusSize a b le
  cases ok_inj (h.symm.trans one)
  exact val

theorem wrap_ok {a b c : Std.Usize} (le : b.val ≤ a.val) (h : lift (Std.Usize.wrapping_sub a b) = ok c) : c.val = a.val-b.val := by
  obtain ⟨z, _, two, val⟩ := Straight.minusSize a b le
  rw [← ok_inj h, two]
  exact val

/-- What `expand` leaves if it does not fail. -/
structure Expanded (o : Object) (oi : Std.Usize) (s : Symbol) (q q' : Queue) (m m' : Marks) : Prop where
  sound : Sound m'
  symbols : m'.symbols = m.symbols
  le : Le m m'
  queue : ∀ r ∈ q.val, r ∈ q'.val
  defined : Defined m' o oi s
  code : ∀ r, held m'.code r → held m.code r ∨ r.1 = oi ∧ ∃ c, o.code.val[r.2.val]? = some c ∧ ∀ n ∈ named (relocsOf o c), (oi, n) ∈ q'.val
  data : ∀ r, held m'.data r → held m.data r ∨ r.1 = oi ∧ ∃ c, o.data.val[r.2.val]? = some c ∧ ∀ n ∈ named (relocsOf o c), (oi, n) ∈ q'.val
  globals : ∀ r, Marked.has m'.globals r → Marked.has m.globals r ∨ r.1 = oi
  tags : ∀ r, Marked.has m'.tags r → Marked.has m.tags r ∨ r.1 = oi

theorem push_initializer_ok {q q' : Queue} {o : Object} {oi gi : Std.Usize} {e}
    (run : reach.push_initializer q o oi gi = ok (e, q')) : ∀ r ∈ q.val, r ∈ q'.val := by
  unfold reach.push_initializer at run
  obtain ⟨v, _, run⟩ := bound run
  obtain ⟨it, _, run⟩ := bound run
  unfold reach.push_initializer_loop at run
  refine PartialLoop.returns (fun x : _ × Queue => ∀ r ∈ q.val, r ∈ x.2.val) (fun y => ∀ r ∈ q.val, r ∈ y.2.val) ?_ (fun _ h => h) run
  rintro ⟨it1, q1⟩ x inv step
  dsimp only at inv step
  unfold reach.push_initializer_loop.body at step
  obtain ⟨⟨o1, it2⟩, _, step⟩ := bound step
  cases o1 with
  | none => cases ok_inj step; exact inv
  | some reference =>
    simp only [uncurry] at step
    split at step
    · obtain ⟨r1, _, step⟩ := bound step
      obtain ⟨cf, _, step⟩ := bound step
      cases cf with
      | Continue val =>
        obtain ⟨q2, hq, step⟩ := bound step
        cases ok_inj step
        intro r mem
        dsimp only
        rw [push_ok hq]
        exact List.mem_append_left _ (inv r mem)
      | Break residual =>
        obtain ⟨_, _, step⟩ := bound step
        cases ok_inj step
        exact inv
    · cases ok_inj step; exact inv

theorem common_ok {s : Symbol} {b} (h : bald_wasm_object.object.Symbol.common s = ok b) : b = true ↔ s.flags.val &&& 3 = 3 := by
  unfold bald_wasm_object.object.Symbol.common at h
  simp only [lift, bind_ok] at h
  rw [← ok_inj h, decide_eq_true_iff, UScalar.eq_equiv, UScalar.val_and]; rfl

theorem absolute_ok {s : Symbol} {b} (h : bald_wasm_object.object.Symbol.absolute s = ok b) : b = true ↔ s.flags.val &&& 0x200 ≠ 0 := by
  unfold bald_wasm_object.object.Symbol.absolute at h
  simp only [lift, bind_ok] at h
  rw [← ok_inj h, bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.val_and]; rfl

theorem undefined_ok {s : Symbol} {b} (h : bald_wasm_object.object.Symbol.undefined s = ok b) : b = true ↔ Undefined s := by
  unfold bald_wasm_object.object.Symbol.undefined at h
  simp only [lift, bind_ok] at h
  rw [← ok_inj h, bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.val_and]; rfl

theorem size_ok (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp

theorem residual_err {α : Type} {residual} {r : core.result.Result α anyhow.Error}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame anyhow.Error) residual = ok r) :
    ∀ x, r ≠ .Ok x := by
  rintro x rfl
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  cases residual with
  | Ok never => cases never
  | Err => simp [core.convert.FromSame] at h

/-- **One step of the walk.** -/
theorem expand_exact {q q' : Queue} {m m' : Marks} {o : Object} {oi si : Std.Usize} {s : Symbol} (sound : Sound m) (numbered : Numbered o)
    (at_ : o.symbols.val[si.val]? = some s) (own : ¬Undefined s)
    (run : reach.expand q m o oi si = ok (.Ok (), q', m')) : Expanded o oi s q q' m m' := by
  have numbers := numbered s (List.mem_of_getElem? at_) own
  unfold reach.expand at run
  obtain ⟨s', hs, run⟩ := bound run
  cases Option.some.inj ((vec_ok hs).symm.trans at_)
  obtain ⟨b, _, run⟩ := bound run
  obtain ⟨b1, _, run⟩ := bound run
  -- No other way out leaves `Ok`.
  have no : ∀ {e : anyhow.Error} {x y}, (ok (core.result.Result.Err e, x, y) : Result (core.result.Result Unit anyhow.Error × Queue × Marks)) ≠
      ok (.Ok (), q', m') := by
    intro e x y h; cases ok_inj h
  have still : Defined m o oi s → (ok (core.result.Result.Ok (), q, m) : Result (core.result.Result Unit anyhow.Error × Queue × Marks)) =
      ok (.Ok (), q', m') → Expanded o oi s q q' m m' := by
    intro d h
    cases ok_inj h
    exact ⟨sound, rfl, .refl _, fun _ h => h, d, fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
  split at run
  · obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    exact (no run).elim
  obtain ⟨b2, h2, run⟩ := bound run
  split at run
  next c => exact still (.inl (.inl ((common_ok h2).mp c))) run
  next c2 =>
  obtain ⟨b3, h3, run⟩ := bound run
  split at run
  next c => exact still (.inl (.inr ((absolute_ok h3).mp c))) run
  next c3 =>
  have tight : ¬Loose s := by
    rintro (e | e)
    · exact c2 ((common_ok h2).mpr e)
    · exact c3 ((absolute_ok h3).mpr e)
  have tags := numbers.1
  have numbers := numbers.2 tight
  split at run
  next kind =>
    have kind : s.kind.val = 0 := by rw [kind]; rfl
    have le := numbers.1 kind
    obtain ⟨i, hi, run⟩ := bound run
    obtain ⟨ci, hc, run⟩ := bound run
    have hi : i.val = s.index.val := by rw [← ok_inj hi]; exact size_ok _
    have count : (alloc.vec.Vec.len o.imports).val = o.imports.val.length := by simp
    have hc : ci.val = i.val-(alloc.vec.Vec.len o.imports).val := by
      first
      | exact minus_ok (by rw [hi, count]; exact le) hc
      | exact wrap_ok (by rw [hi, count]; exact le) hc
    obtain ⟨⟨b4, r⟩, h4, run⟩ := bound run
    obtain ⟨good, exact_, old⟩ := insert_exact sound.code h4
    have new : held r (oi, ci) := (exact_ _).mpr (.inl rfl)
    simp only [uncurry] at run
    split at run
    · obtain ⟨c, h5, run⟩ := bound run
      obtain ⟨q1, h6, run⟩ := bound run
      have h5 := vec_ok h5
      have h6 := relocs_exact h6
      cases ok_inj run
      refine ⟨{ sound with code := good }, rfl, { Le.refl m with code := fun r h => (exact_ _).mpr (.inr h) },
        fun r mem => by rw [h6]; exact List.mem_append_left _ mem, .inr (by rw [kind]; exact ⟨ci, by omega, new⟩), ?_, ?_, fun _ h => .inl h, fun _ h => .inl h⟩
      <;> intro r h
      <;> first
      | exact .inl h
      | rcases (exact_ _).mp h with rfl | h
        · exact .inr ⟨rfl, c, h5, fun n mem => by rw [h6]; exact List.mem_append_right _ (List.mem_map_of_mem mem)⟩
        · exact .inl h
    next same =>
      cases ok_inj run
      refine ⟨{ sound with code := good }, rfl, { Le.refl m with code := fun r h => (exact_ _).mpr (.inr h) },
        fun _ mem => mem, .inr (by rw [kind]; exact ⟨ci, by omega, new⟩), ?_, ?_, fun _ h => .inl h, fun _ h => .inl h⟩ <;> intro r h <;> first
      | exact .inl h
      | rcases (exact_ _).mp h with rfl | h
        · exact .inl (old (by simpa using same))
        · exact .inl h
  next kind =>
    have kind : s.kind.val = 1 := by rw [kind]; rfl
    obtain ⟨ci, hi, run⟩ := bound run
    have hi : ci.val = s.index.val := by rw [← ok_inj hi]; exact size_ok _
    obtain ⟨⟨b4, r⟩, h4, run⟩ := bound run
    obtain ⟨good, exact_, old⟩ := insert_exact sound.data h4
    have new : held r (oi, ci) := (exact_ _).mpr (.inl rfl)
    simp only [uncurry] at run
    split at run
    · obtain ⟨c, h5, run⟩ := bound run
      obtain ⟨q1, h6, run⟩ := bound run
      have h5 := vec_ok h5
      have h6 := relocs_exact h6
      cases ok_inj run
      refine ⟨{ sound with data := good }, rfl, { Le.refl m with data := fun r h => (exact_ _).mpr (.inr h) },
        fun r mem => by rw [h6]; exact List.mem_append_left _ mem, .inr (by rw [kind]; exact ⟨ci, by omega, new⟩), ?_, ?_, fun _ h => .inl h, fun _ h => .inl h⟩
      <;> intro r h
      <;> first
      | exact .inl h
      | rcases (exact_ _).mp h with rfl | h
        · exact .inr ⟨rfl, c, h5, fun n mem => by rw [h6]; exact List.mem_append_right _ (List.mem_map_of_mem mem)⟩
        · exact .inl h
    next same =>
      cases ok_inj run
      refine ⟨{ sound with data := good }, rfl, { Le.refl m with data := fun r h => (exact_ _).mpr (.inr h) },
        fun _ mem => mem, .inr (by rw [kind]; exact ⟨ci, by omega, new⟩), ?_, ?_, fun _ h => .inl h, fun _ h => .inl h⟩ <;> intro r h <;> first
      | exact .inl h
      | rcases (exact_ _).mp h with rfl | h
        · exact .inl (old (by simpa using same))
        · exact .inl h
  next kind =>
    have kind : s.kind.val = 2 := by rw [kind]; rfl
    have le := numbers.2 kind
    obtain ⟨i, hi, run⟩ := bound run
    obtain ⟨ci, hc, run⟩ := bound run
    have hi : i.val = s.index.val := by rw [← ok_inj hi]; exact size_ok _
    have count : (alloc.vec.Vec.len o.globals).val = o.globals.val.length := by simp
    have hc : ci.val = i.val-(alloc.vec.Vec.len o.globals).val := by
      first
      | exact minus_ok (by rw [hi, count]; exact le) hc
      | exact wrap_ok (by rw [hi, count]; exact le) hc
    obtain ⟨⟨b4, r⟩, h4, run⟩ := bound run
    have exact_ := set_exact h4
    have new : Marked.has r (oi, ci) := (exact_ _).mpr (.inl rfl)
    simp only [uncurry] at run
    have settle : ∀ q1 : Queue, (∀ r ∈ q.val, r ∈ q1.val) → Expanded o oi s q q1 m { m with globals := r } := fun q1 grows =>
      ⟨⟨sound.symbols, sound.code, sound.data⟩, rfl, { Le.refl m with globals := fun r h => (exact_ _).mpr (.inr h) }, grows,
        .inr (by rw [kind]; exact ⟨ci, by omega, new⟩), fun _ h => .inl h, fun _ h => .inl h, fun r h => ((exact_ _).mp h).symm.imp id fun e => by rw [e], fun _ h => .inl h⟩
    split at run
    · obtain ⟨⟨r1, q1⟩, h5, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Continue _ =>
        obtain ⟨c, _, run⟩ := bound run
        obtain ⟨q2, h6, run⟩ := bound run
        cases ok_inj run
        refine settle _ fun r mem => ?_
        rw [relocs_exact h6]
        exact List.mem_append_left _ (push_initializer_ok h5 r mem)
      | Break residual =>
        obtain ⟨r2, h6, run⟩ := bound run
        have h6 := residual_err h6
        cases ok_inj run
        exact (h6 () rfl).elim
    · cases ok_inj run
      exact settle _ fun _ mem => mem
  next kind =>
    have kind : s.kind.val = 4 := by rw [kind]; rfl
    have le := tags kind
    obtain ⟨i, hi, run⟩ := bound run
    obtain ⟨ci, hc, run⟩ := bound run
    have hi : i.val = s.index.val := by rw [← ok_inj hi]; exact size_ok _
    have count : (alloc.vec.Vec.len o.tag_imports).val = o.tag_imports.val.length := by simp
    have hc : ci.val = i.val-(alloc.vec.Vec.len o.tag_imports).val := by
      first
      | exact minus_ok (by rw [hi, count]; exact le) hc
      | exact wrap_ok (by rw [hi, count]; exact le) hc
    obtain ⟨⟨b4, r⟩, h4, run⟩ := bound run
    have exact_ := set_exact h4
    have new : Marked.has r (oi, ci) := (exact_ _).mpr (.inl rfl)
    simp only [uncurry] at run
    have settle : ∀ q1 : Queue, (∀ r ∈ q.val, r ∈ q1.val) → Expanded o oi s q q1 m { m with tags := r } := fun q1 grows =>
      ⟨⟨sound.symbols, sound.code, sound.data⟩, rfl, { Le.refl m with tags := fun r h => (exact_ _).mpr (.inr h) }, grows,
        .inr (by rw [kind]; exact ⟨ci, by omega, new⟩), fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h, fun r h => ((exact_ _).mp h).symm.imp id fun e => by rw [e]⟩
    cases ok_inj run
    exact settle _ fun _ mem => mem
  next kind =>
    have kind : s.kind.val = 5 := by rw [kind]; rfl
    exact still (.inr (by rw [kind]; trivial)) run
  next =>
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    exact (no run).elim

#print axioms expand_exact
end WasmReach
