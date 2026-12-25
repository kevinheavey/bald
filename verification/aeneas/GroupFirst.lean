import GroupLoaded
import SeedNeeds

/-! As long as no group is read again, `GroupPasses` makes every visit and only puts its notes off, so its calls return. -/
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_group_passes
open bald_resolve_extract_pipeline.bald_input_facts.member (LazySym)
open bald_resolve_extract_pipeline.bald_resolve_lazy_table (LazyTable EntryRef)
namespace GroupNotes
open LoopWalk
open bald_resolve_extract_pipeline.bald_resolve_scan_order (Visit)
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Tracking := tracking.GroupTracking (σ := σ)

/-- The tracker puts off at most `n` notes. -/
def Puts_off (E : alloc.vec.Vec Eager) (n : Nat) (g : Tracking (σ := σ)) : Prop :=
  ∃ (b : GroupPasses) (d : deferred.Deferred), g = .All b ∧ b.eager = E ∧ b.deferred = some d ∧ d.frontier.val ≤ E.val.length ∧ d.events.val.length ≤ n

/-- A visit in the first pass is made. -/
theorem first_pass {E : alloc.vec.Vec Eager} (o : Ordered E) {n : Nat} {g : Tracking (σ := σ)} (w : Puts_off E n g) {v : Visit} (first : v.pass = 0#u32) :
    ∃ g', tracking.GroupTracking.allows g v = ok (true, g') ∧ Puts_off E n g' := by
  obtain ⟨b, d, rfl, rfl, hd, small, few⟩ := w
  obtain ⟨sum, f', vf, eq⟩ := defer_bounded (σ := σ) o hd small v
  have cl := cut_le b.eager v
  have run : GroupPasses.allows (σ := σ) b v = ok (true, { b with deferred := some { d with frontier := f' } }) := by
    unfold GroupPasses.allows
    refine (Straight.pass (x := (true, { b with deferred := some { d with frontier := f' } })) (eq.trans ?_) _).trans rfl
    unfold bounded
    exact (Straight.pass (x := (v.rank, v.pass)) rfl _).trans (ite_eq_left first)
  exact ⟨_, (Straight.pass run _).trans rfl, _, _, rfl, rfl, rfl, by show f'.val ≤ _; omega, few⟩

variable {R : Type} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))} {rename : R} {lazy : LazyTable} {v : Visit}

theorem add_ends (i : Std.Usize) (w : alloc.vec.Vec Late) (n : Slice Std.U8) (k : deferred.Replayed) (room : w.val.length < Std.Usize.max) :
    ∃ w', deferred.Deferred.add ⟨i, w⟩ v n k = ok ⟨i, w'⟩ ∧ w'.val.length ≤ w.val.length + 1 := by
  obtain ⟨w', put, is⟩ := Straight.result (alloc.vec.Vec.push_spec w (i, v, n, k) (by scalar_tac))
  exact ⟨w', (Straight.pass put _).trans rfl, by rw [is]; simp⟩

/-- A loop that puts off at most one note for each item ends. -/
theorem loop_ends {It T : Type} {left : It → List T} {body : It × Waits → Result (ControlFlow (It × Waits) Waits)} (P : T → Prop)
    (one : ∀ it (w : Waits), w.2.val.length < Std.Usize.max → (left it = [] ∧ body (it, w) = ok (done w)) ∨
      ∃ x it', left it = x :: left it' ∧ (P x → ∃ w', body (it, w) = ok (cont (it', w')) ∧ w'.1 = w.1 ∧ w'.2.val.length ≤ w.2.val.length + 1)) :
    ∀ (l : List T) it (w : Waits), left it = l → (∀ x ∈ l, P x) → w.2.val.length + l.length < Std.Usize.max →
      ∃ w', loop body (it, w) = ok w' ∧ w'.1 = w.1 ∧ w'.2.val.length ≤ w.2.val.length + l.length := by
  intro l
  induction l with
  | nil =>
    intro it w e _ room
    rcases one it w (by simpa using room) with ⟨_, run⟩ | ⟨_, _, e', _⟩
    · exact ⟨w, by rw [unroll]; exact (Straight.pass run _).trans rfl, rfl, Nat.le_add_right _ _⟩
    · rw [e] at e'; cases e'
  | cons x l ih =>
    intro it w e all room
    rw [List.length_cons] at room
    rcases one it w (by omega) with ⟨e', _⟩ | ⟨y, it', e', step⟩
    · rw [e] at e'; cases e'
    · rw [e] at e'
      obtain ⟨rfl, rfl⟩ := List.cons.inj e'
      obtain ⟨w1, run, s1, l1⟩ := step (all _ List.mem_cons_self)
      obtain ⟨w2, rest, s2, l2⟩ := ih it' w1 rfl (fun y hy => all y (List.mem_cons_of_mem _ hy)) (by omega)
      exact ⟨w2, by rw [unroll]; exact (Straight.pass run _).trans rest, s2.trans s1, by rw [List.length_cons]; omega⟩

/-- **A loaded member is noted**, if the names can be renamed and the state of its entries can be read. -/
theorem member_ends {E : alloc.vec.Vec Eager} {n : Nat} {g : Tracking (σ := σ)} (w : Puts_off E n g) (i : Std.Usize) {symbols : Slice LazySym} {meta_} {entries : Slice (Option EntryRef)}
    (called : ∀ s, ∃ o, names.call rename s = ok o) (states : ∀ x, some x ∈ entries.val → ∃ s, bald_resolve_lazy_table.EntryRef.definition_state x lazy = ok s)
    (room : n + 3 * symbols.val.length < Std.Usize.max) :
    ∃ g', tracking.GroupTracking.extracted (σ := σ) names g lazy (i, v) symbols meta_ entries rename = ok g' ∧ Puts_off E (n + 3 * symbols.val.length) g' := by
  obtain ⟨b, d, rfl, rfl, hd, small, few⟩ := w
  obtain ⟨⟨i1, w1⟩, run1, s1, l1⟩ : ∃ w', deferred.GroupPasses.defer_extracted_loop0 names (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym) v rename d.frontier d.events = ok w' ∧
      w'.1 = d.frontier ∧ w'.2.val.length ≤ d.events.val.length + symbols.val.length := by
    unfold deferred.GroupPasses.defer_extracted_loop0
    refine loop_ends (left := items) (fun _ => True) (fun it w room => ?_) symbols.val ⟨symbols, 0⟩ (d.frontier, d.events) (by simp [items]) (fun _ _ => trivial) (by dsimp only; omega)
    dsimp only
    unfold deferred.GroupPasses.defer_extracted_loop0.body
    rcases next_item it with ⟨e, nx⟩ | ⟨x, it', e, nx⟩
    · exact .inl ⟨e, (Straight.pass nx _).trans rfl⟩
    · refine .inr ⟨x, it', e, fun _ => ?_⟩
      cases x with
      | WeakUndef nm =>
        obtain ⟨o, call⟩ := called nm
        obtain ⟨w', add, len⟩ := add_ends (v := v) w.1 w.2 (o.getD nm) (.Eager .WeakReference) room
        refine ⟨(w.1, w'), (Straight.pass nx _).trans ?_, rfl, len⟩
        refine (Straight.pass call _).trans ((Straight.pass (x := o.getD nm) (by cases o <;> rfl) _).trans ?_)
        exact (Straight.pass (x := deferred.Replayed.Eager .WeakReference) rfl _).trans ((Straight.pass add _).trans rfl)
      | _ => exact ⟨w, (Straight.pass nx _).trans rfl, rfl, Nat.le_succ _⟩
  obtain ⟨⟨i2, w2⟩, run2, s2, l2⟩ : ∃ w', deferred.GroupPasses.defer_extracted_loop1 names (⟨⟨symbols, 0⟩, ⟨entries, 0⟩⟩ : Pairs) lazy v rename i1 w1 = ok w' ∧
      w'.1 = i1 ∧ w'.2.val.length ≤ w1.val.length + symbols.val.length := by
    have short : (symbols.val.zip entries.val).length ≤ symbols.val.length := by rw [List.length_zip]; exact Nat.min_le_left _ _
    suffices ∃ w', deferred.GroupPasses.defer_extracted_loop1 names (⟨⟨symbols, 0⟩, ⟨entries, 0⟩⟩ : Pairs) lazy v rename i1 w1 = ok w' ∧
        w'.1 = i1 ∧ w'.2.val.length ≤ w1.val.length + (symbols.val.zip entries.val).length by
      obtain ⟨w', a, b, c⟩ := this
      exact ⟨w', a, b, by omega⟩
    unfold deferred.GroupPasses.defer_extracted_loop1
    refine loop_ends (left := pairs) (fun x => ∀ y, x.2 = some y → ∃ s, bald_resolve_lazy_table.EntryRef.definition_state y lazy = ok s) (fun it w room => ?_) (symbols.val.zip entries.val) ⟨⟨symbols, 0⟩, ⟨entries, 0⟩⟩ (i1, w1)
      (by simp [pairs, items]) (fun x hx y e => states y (by have := (List.of_mem_zip hx).2; rwa [e] at this)) (by dsimp only at l1 ⊢; omega)
    dsimp only
    unfold deferred.GroupPasses.defer_extracted_loop1.body
    obtain ⟨o, it', nx, ⟨e, rfl⟩ | ⟨⟨x, entry⟩, e, rfl⟩⟩ := next_pair it
    · exact .inl ⟨e, (Straight.pass nx _).trans rfl⟩
    · refine .inr ⟨(x, entry), it', e, fun state => ?_⟩
      cases x with
      | StrongUndef nm =>
        obtain ⟨o, call⟩ := called nm
        obtain ⟨b1, known_⟩ : ∃ b1, core.option.Option.is_none_or (deferred.GroupPasses.defer_extracted.closure.Insts.CoreOpsFunctionFnOnceTupleEntryRefBool names) entry lazy = ok b1 := by
          cases entry with
          | none => exact ⟨_, rfl⟩
          | some y =>
            obtain ⟨s, read_⟩ := state y rfl
            obtain ⟨c, is⟩ : ∃ c, bald_resolve_lazy_table.Definition.is_defined s = ok c := by
              cases s <;> simp [bald_resolve_lazy_table.Definition.is_defined, SeedNeeds.differs]
            exact ⟨_, (Straight.pass read_ _).trans ((Straight.pass is _).trans rfl)⟩
        obtain ⟨w', add, len⟩ := add_ends (v := v) w.1 w.2 (o.getD nm) (if b1 then .Eager .StrongReference else .DefinedReference) room
        refine ⟨(w.1, w'), (Straight.pass nx _).trans ?_, rfl, len⟩
        refine (Straight.pass known_ _).trans ((Straight.pass (x := if b1 then deferred.Replayed.Eager .StrongReference else .DefinedReference) (by cases b1 <;> rfl) _).trans ?_)
        refine (Straight.pass call _).trans ((Straight.pass (x := o.getD nm) (by cases o <;> rfl) _).trans ?_)
        exact (Straight.pass add _).trans rfl
      | Common nm =>
        obtain ⟨w', add, len⟩ := add_ends (v := v) w.1 w.2 nm (.Eager .Common) room
        refine ⟨(w.1, w'), (Straight.pass nx _).trans ?_, rfl, len⟩
        exact (Straight.pass (x := deferred.Replayed.Eager .Common) rfl _).trans ((Straight.pass add _).trans rfl)
      | _ => exact ⟨w, (Straight.pass nx _).trans rfl, rfl, Nat.le_succ _⟩
  obtain ⟨⟨i3, w3⟩, run3, s3, l3⟩ : ∃ w', deferred.GroupPasses.defer_extracted_loop2 (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym) v i2 w2 = ok w' ∧
      w'.1 = i2 ∧ w'.2.val.length ≤ w2.val.length + symbols.val.length := by
    unfold deferred.GroupPasses.defer_extracted_loop2
    refine loop_ends (left := items) (fun _ => True) (fun it w room => ?_) symbols.val ⟨symbols, 0⟩ (i2, w2) (by simp [items]) (fun _ _ => trivial) (by dsimp only at l1 l2 ⊢; omega)
    dsimp only
    unfold deferred.GroupPasses.defer_extracted_loop2.body
    rcases next_item it with ⟨e, nx⟩ | ⟨x, it', e, nx⟩
    · exact .inl ⟨e, (Straight.pass nx _).trans rfl⟩
    · refine .inr ⟨x, it', e, fun _ => ?_⟩
      cases x with
      | Def nm =>
        obtain ⟨w', add, len⟩ := add_ends (v := v) w.1 w.2 nm (.Eager .WeakDefinition) room
        refine ⟨(w.1, w'), (Straight.pass nx _).trans ?_, rfl, len⟩
        exact (Straight.pass (x := deferred.Replayed.Eager .WeakDefinition) rfl _).trans ((Straight.pass add _).trans rfl)
      | StrongDef nm =>
        obtain ⟨w', add, len⟩ := add_ends (v := v) w.1 w.2 nm (.Eager .StrongDefinition) room
        refine ⟨(w.1, w'), (Straight.pass nx _).trans ?_, rfl, len⟩
        exact (Straight.pass (x := deferred.Replayed.Eager .StrongDefinition) rfl _).trans ((Straight.pass add _).trans rfl)
      | _ => exact ⟨w, (Straight.pass nx _).trans rfl, rfl, Nat.le_succ _⟩
  dsimp only at s1 s2 s3 l1 l2 l3
  subst s1; subst s2; subst s3
  have run : GroupPasses.extracted (σ := σ) names b lazy v symbols entries rename = ok { b with deferred := some ⟨d.frontier, w3⟩ } := by
    unfold GroupPasses.extracted
    refine (Straight.pass (x := (true, { b with deferred := some ⟨d.frontier, w3⟩ })) ?_ _).trans rfl
    unfold deferred.GroupPasses.defer_extracted
    rw [hd]
    refine (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym)) rfl _).trans ((Straight.pass run1 _).trans ?_)
    refine (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym)) rfl _).trans ((Straight.pass (zipped symbols entries) _).trans ((Straight.pass run2 _).trans ?_))
    exact (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym)) rfl _).trans ((Straight.pass run3 _).trans rfl)
  exact ⟨_, (Straight.pass run _).trans rfl, _, _, rfl, rfl, rfl, small, by show w3.val.length ≤ _; omega⟩

/-- However a member is noted, the tracker goes on to put its notes off. -/
theorem member_puts {E : alloc.vec.Vec Eager} {n : Nat} {g g' : Tracking (σ := σ)} (w : Puts_off E n g) {i : Std.Usize} {symbols : Slice LazySym} {meta_} {entries : Slice (Option EntryRef)}
    (run : tracking.GroupTracking.extracted (σ := σ) names g lazy (i, v) symbols meta_ entries rename = ok g') : ∃ n', Puts_off E n' g' := by
  obtain ⟨b, d, rfl, rfl, hd, small, few⟩ := w
  obtain ⟨b', first, run⟩ := ParseRun.bind_ok.mp run
  cases ParseRun.same run
  unfold GroupPasses.extracted at first
  obtain ⟨⟨b0, g0⟩, first, run⟩ := ParseRun.bind_ok.mp first
  unfold deferred.GroupPasses.defer_extracted at first
  rw [hd] at first
  have first := (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym)) rfl _).symm.trans first
  obtain ⟨o1, l1, first⟩ := ParseRun.bind_ok.mp first
  obtain ⟨e1, -⟩ := puts_all (defer_asks l1)
  have first := (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym)) rfl _).symm.trans first
  have first := (Straight.pass (zipped symbols entries) _).symm.trans first
  obtain ⟨o2, l2, first⟩ := ParseRun.bind_ok.mp first
  obtain ⟨e2, -⟩ := puts_all (defer_uses l2)
  have first := (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter LazySym)) rfl _).symm.trans first
  obtain ⟨o3, l3, first⟩ := ParseRun.bind_ok.mp first
  obtain ⟨e3, -⟩ := puts_all (defer_gives l3)
  cases ParseRun.same first
  cases ParseRun.same run
  exact ⟨_, _, _, rfl, rfl, rfl, by show o3.1.val ≤ _; rw [e3, e2, e1]; exact small, Nat.le_refl _⟩
#print axioms first_pass
#print axioms member_ends
end GroupNotes
