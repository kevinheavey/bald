import LinkArchiveInputs

/-! The finishing stage has nothing to do. -/
namespace LinkArchive
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

open LinkFinish LinkEdit LinkEvaluate
reach readBundle readItem edit Bundle Bundle.required from LinkReferenceStaticLink in LinkReference.StaticLink

-- Normalization partitions the symbols into locals and nonlocals.
private theorem normal_symbol_count (x : LinkEdit.Object) : x.normal.symbols.size = x.symbols.size := by
  simp only [Object.normal, Object.symbolOrder, Array.size_map, Array.size_append, ← Array.countP_eq_size_filter]
  simpa using (Array.size_eq_countP_add_countP (xs := Array.range x.symbols.size) (p := fun i => x.symbols[i]?.all Symbol.isLocal)).symm

private theorem change_symbols {o : Options} {x y : LinkEdit.Object} (plain : o.wrap.isEmpty = true)
    (change : o.change false x = .ok y) : y.symbols = x.symbols := by
  simp only [Options.change, plain, ite_true, Bool.false_eq_true, ite_false, Object.mergeFrames] at change
  split at change
  · cases change; rfl
  obtain ⟨_,_,e⟩ := LinkEdit.bind_read change
  cases e
  rfl

private theorem mark_increases_count (x : LinkEdit.Object) (i : Nat) (all : Bool) :
    x.symbols.size < (mark i x all).normal.symbols.size := by
  rw [normal_symbol_count]
  simp [mark]
  omega

-- Only the marker branch can extend the array. It returns a replacement file,
-- and encoding checks that decoding that file recovers the extra symbols.
private theorem no_marks {o : Options} {name : String} {hide : Bool} {b : ByteArray} {s t : Inputs} {r : Option ByteArray}
    (h : (o.object name hide b).run s = .ok (r,t))
    (same : r = none ∨ (hide = false ∧ o.wrap.isEmpty = true ∧ r = some b)) : t.marked = s.marked := by
  unfold Options.object at h
  have lift_run {α : Type} (x : Except String α) (a : Inputs) :
      (liftM x : Edit α).run a = x >>= fun v => pure (v,a) := rfl
  repeat' split at h
  all_goals simp only [StateT.run_bind, StateT.run_pure, StateT.run_modify, lift_run, pure_bind, bind_assoc] at h
  all_goals try obtain ⟨y,change,h⟩ := LinkEdit.bind_read h
  all_goals try cases h; rfl
  rename_i x decoded _
  repeat' split at h
  all_goals simp only [StateT.run_bind, StateT.run_modify, StateT.run_get, StateT.run_pure, lift_run, pure_bind] at h
  all_goals try obtain ⟨_,edited,h⟩ := LinkEdit.bind_read h
  all_goals cases h
  all_goals try rfl
  -- Here the object was marked.
  unfold Options.edited at edited
  obtain ⟨new,encoded,e⟩ := LinkEdit.bind_read edited
  obtain ⟨_,_,e⟩ := LinkEdit.bind_read e
  obtain ⟨_,_,e⟩ := LinkEdit.bind_read e
  cases e
  rcases same with impossible | ⟨rfl,plain,eq⟩
  · cases impossible
  cases eq
  have read := LinkEdit.encode_sound encoded
  have bigger := mark_increases_count y s.marked.size (o.map.isSome || o.emitRelocs)
  rw [change_symbols plain change, ← Except.ok.inj (decoded.symm.trans read)] at bigger
  exact (Nat.lt_irrefl _ bigger).elim

-- The first bundle contains the original bytes even after Options.file applied getD.
private theorem file_marks {o : Options} {flags : ScriptSource.Flags} {b : ByteArray} {t : Inputs}
    (plain : o.wrap.isEmpty = true) (single : flags.whole = false)
    (opens : go (Command.openInput "c.o" false) files = .ok (.object b))
    (h : ((readBundle (some o) true (.file "c.o" flags)).run {} : Snapshot _).run files =
      .ok (Bundle.required [.object b],t)) : t.marked = #[] := by
  have lift_run {α : Type} (x : Snapshot α) (s : Inputs) :
      StateT.run (liftM x : StateT Inputs Snapshot α) s = x >>= fun a => pure (a,s) := rfl
  have edit_run {α : Type} (x : Edit α) (s : Inputs) : StateT.run (m := Snapshot) (edit x) s = Disk.lift (x.run s) := rfl
  rw [← go_is] at h
  unfold readBundle readItem at h
  simp only [single, StateT.run_bind, lift_run, edit_run, go_bind, go_lift, go_pure, opens,
    ok_bind, Option.elim_some, StateT.run_pure, Options.file] at h
  cases e : (o.object "c.o" false b).run {} with
  | error _ => rw [e] at h; cases h
  | ok p =>
    obtain ⟨r,u⟩ := p
    rw [e] at h
    simp only [bind, Except.bind, pure, Except.pure, go_is] at h
    change Except.ok (Bundle.required [.object (r.getD b)], u) = _ at h
    simp only [Except.ok.injEq, Prod.mk.injEq, Bundle.required.injEq, List.cons.injEq] at h
    obtain ⟨⟨bytes,_⟩,rfl⟩ := h
    refine no_marks e ?_
    cases r with
    | none => exact .inl rfl
    | some a => exact .inr ⟨rfl, plain, congrArg some (Whole.Input.object.inj bytes)⟩

private theorem idle_of_empty {s : Inputs} {o : Options} (empty : s.marked = #[]) (off : o.active = false) :
    (s.stage o).idle = true := by
  simp only [Inputs.stage, empty, off]
  rfl

theorem quiet : (known.stage j1.finish).idle = true := by
  have opens : go (Command.openInput "c.o" false) files = .ok (.object caller) := by rw [go_is]; kernel_rfl
  have first := file_marks (by kernel_rfl) (by kernel_rfl) opens read_first
  exact idle_of_empty ((no_marks kept_member (.inl rfl)).trans first) (by kernel_rfl)

end LinkArchive
