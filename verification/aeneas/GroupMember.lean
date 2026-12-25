import GroupDefer

/-! `extracted`: `GroupPasses` notes the symbols of a loaded member, at once or for a later replay. Both give the same list of symbols. -/
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_group_passes
open bald_resolve_extract_pipeline.bald_resolve_group_growing
open bald_resolve_extract_pipeline.bald_input_facts.member (LazySym)
open bald_resolve_extract_pipeline.bald_resolve_lazy_table (LazyTable EntryRef)
namespace GroupNotes
open GroupTrack (Notes)
open LoopWalk
open bald_resolve_extract_pipeline.bald_resolve_scan_order (Visit)
variable {σ : Type} [Foreign σ]

/-! ### The symbols of a member -/
section
variable {R : Type} (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))) (rename : R) (lazy : LazyTable) (v : Visit)

/-- The name that a symbol stands for. -/
def Named (n m : Slice Std.U8) : Prop := ∃ o, names.call rename n = ok o ∧ m = o.getD n
/-- An archive member defines the name in the lazy table. -/
def Known (e : Option EntryRef) : Prop := ∃ x d, e = some x ∧ bald_resolve_lazy_table.EntryRef.definition_state x lazy = ok d ∧ bald_resolve_lazy_table.Definition.is_defined d = ok true

/-- First the weak references. -/
def Asks : LazySym → List Rec → Prop
  | .WeakUndef n, rs => ∃ m, Named names rename n m ∧ rs = [(v, m, .Eager .WeakReference)]
  | _, rs => rs = []
/-- Then the strong ones and the common symbols. -/
def Uses : LazySym × Option EntryRef → List Rec → Prop
  | (.StrongUndef n, e), rs => ∃ m, Named names rename n m ∧ (rs = [(v, m, .Eager .StrongReference)] ∨ (Known lazy e ∧ rs = [(v, m, .DefinedReference)]))
  | (.Common n, _), rs => rs = [(v, n, .Eager .Common)]
  | _, rs => rs = []
/-- The definitions come last. -/
def Gives : LazySym → List Rec → Prop
  | .Def n, rs => rs = [(v, n, .Eager .WeakDefinition)]
  | .StrongDef n, rs => rs = [(v, n, .Eager .StrongDefinition)]
  | _, rs => rs = []
end

inductive Each {T : Type} (P : T → List Rec → Prop) : List T → List Rec → Prop
  | nil : Each P [] []
  | cons {x xs a b} : P x a → Each P xs b → Each P (x :: xs) (a ++ b)

/-! ### The deferred form -/
abbrev Waits := Std.Usize × alloc.vec.Vec Late
/-- The symbols of one item are put behind those that wait. -/
def Puts {T : Type} (P : T → List Rec → Prop) (x : T) (a b : Waits) : Prop := b.1 = a.1 ∧ ∃ rs, P x rs ∧ b.2.val = a.2.val ++ rs.map (a.1, ·)

theorem puts_all {T : Type} {P : T → List Rec → Prop} {l : List T} {a b : Waits} (h : Walk (Puts P) l a b) : b.1 = a.1 ∧ ∃ rs, Each P l rs ∧ b.2.val = a.2.val ++ rs.map (a.1, ·) := by
  induction h with
  | nil => exact ⟨rfl, [], .nil, by simp⟩
  | cons s _ ih =>
    obtain ⟨e, rs, p, q⟩ := s
    obtain ⟨e', rs', p', q'⟩ := ih
    exact ⟨e'.trans e, _, .cons p p', by rw [q', q, e, List.map_append, List.append_assoc]⟩

theorem opened {o : Option (Slice Std.U8)} {n m : Slice Std.U8} (h : lift (core.option.Option.unwrap_or o n) = ok m) : m = o.getD n := by
  cases o <;> exact (ParseRun.same h).symm

theorem add_exact {d d' : deferred.Deferred} {v n k} (run : deferred.Deferred.add d v n k = ok d') : d'.frontier = d.frontier ∧ d'.events.val = d.events.val ++ [(d.frontier, (v, n, k))] := by
  unfold deferred.Deferred.add at run
  obtain ⟨w, push, run⟩ := ParseRun.bind_ok.mp run
  cases ParseRun.same run
  refine ⟨rfl, ?_⟩
  by_cases room : d.events.val.length < Std.Usize.max
  · obtain ⟨w', push', vw⟩ := Straight.result (alloc.vec.Vec.push_spec d.events (d.frontier, v, n, k) room)
    cases ParseRun.same (push.symm.trans push')
    exact vw
  · unfold alloc.vec.Vec.push at push
    dsimp only at push
    split at push
    · rename_i h; simp at h; scalar_tac
    · simp at push

section
variable {R : Type} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))} {rename : R} {lazy : LazyTable} {v : Visit}

theorem defer_asks {it : core.slice.iter.Iter LazySym} {i : Std.Usize} {w : alloc.vec.Vec Late} {o} (run : deferred.GroupPasses.defer_extracted_loop0 names it v rename i w = ok o) :
    Walk (Puts (Asks names rename v)) (items it) (i, w) o := by
  unfold deferred.GroupPasses.defer_extracted_loop0 at run
  obtain ⟨_, h, rfl⟩ := walk (St := Waits) items id (Puts (Asks names rename v)) (fun it st r body => by
    obtain ⟨i, w⟩ := st
    unfold deferred.GroupPasses.defer_extracted_loop0.body at body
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
        obtain ⟨kind, made, body⟩ := ParseRun.bind_ok.mp body
        cases ParseRun.same made
        obtain ⟨d, add, body⟩ := ParseRun.bind_ok.mp body
        obtain ⟨a, b⟩ := add_exact add
        exact ⟨(d.frontier, d.events), e, rfl, ⟨a, _, ⟨_, ⟨o, call, called⟩, rfl⟩, b⟩, (ParseRun.same body).symm⟩
      | _ => exact ⟨(i, w), e, rfl, ⟨rfl, [], rfl, by simp⟩, (ParseRun.same body).symm⟩) _ (st := (i, w)) rfl run
  exact h

theorem defer_gives {it : core.slice.iter.Iter LazySym} {i : Std.Usize} {w : alloc.vec.Vec Late} {o} (run : deferred.GroupPasses.defer_extracted_loop2 it v i w = ok o) :
    Walk (Puts (Gives v)) (items it) (i, w) o := by
  unfold deferred.GroupPasses.defer_extracted_loop2 at run
  obtain ⟨_, h, rfl⟩ := walk (St := Waits) items id (Puts (Gives v)) (fun it st r body => by
    obtain ⟨i, w⟩ := st
    unfold deferred.GroupPasses.defer_extracted_loop2.body at body
    dsimp only at body
    rcases next_item it with ⟨e, n⟩ | ⟨x, it', e, n⟩
    · have body := (Straight.pass n _).symm.trans body
      exact .inl ⟨e, (ParseRun.same body).symm⟩
    · have body := (Straight.pass n _).symm.trans body
      refine .inr ⟨x, items it', it', ?_⟩
      cases x with
      | Def nm =>
        obtain ⟨kind, made, body⟩ := ParseRun.bind_ok.mp body
        cases ParseRun.same made
        obtain ⟨d, add, body⟩ := ParseRun.bind_ok.mp body
        obtain ⟨a, b⟩ := add_exact add
        exact ⟨(d.frontier, d.events), e, rfl, ⟨a, _, rfl, b⟩, (ParseRun.same body).symm⟩
      | StrongDef nm =>
        obtain ⟨kind, made, body⟩ := ParseRun.bind_ok.mp body
        cases ParseRun.same made
        obtain ⟨d, add, body⟩ := ParseRun.bind_ok.mp body
        obtain ⟨a, b⟩ := add_exact add
        exact ⟨(d.frontier, d.events), e, rfl, ⟨a, _, rfl, b⟩, (ParseRun.same body).symm⟩
      | _ => exact ⟨(i, w), e, rfl, ⟨rfl, [], rfl, by simp⟩, (ParseRun.same body).symm⟩) _ (st := (i, w)) rfl run
  exact h

/-- Only a name that a member defines is not asked for at once. -/
theorem known {e : Option EntryRef} {b : Bool} (h : core.option.Option.is_none_or (deferred.GroupPasses.defer_extracted.closure.Insts.CoreOpsFunctionFnOnceTupleEntryRefBool names) e lazy = ok b) :
    b = true ∨ (b = false ∧ Known lazy e) := by
  cases e with
  | none => exact .inl (ParseRun.same h).symm
  | some x =>
    obtain ⟨d, h1, h⟩ := ParseRun.bind_ok.mp (show (do
      let d ← bald_resolve_lazy_table.EntryRef.definition_state x lazy
      let b ← bald_resolve_lazy_table.Definition.is_defined d
      ok (decide (¬ b = true))) = ok b from h)
    obtain ⟨c, h2, h⟩ := ParseRun.bind_ok.mp h
    cases c with
    | true => exact .inr ⟨by simpa using h.symm, x, d, rfl, h1, h2⟩
    | false => exact .inl (by simpa using h.symm)

theorem defer_uses {it : Pairs} {i : Std.Usize} {w : alloc.vec.Vec Late} {o} (run : deferred.GroupPasses.defer_extracted_loop1 names it lazy v rename i w = ok o) :
    Walk (Puts (Uses names rename lazy v)) (pairs it) (i, w) o := by
  unfold deferred.GroupPasses.defer_extracted_loop1 at run
  obtain ⟨_, h, rfl⟩ := walk (St := Waits) pairs id (Puts (Uses names rename lazy v)) (fun it st r body => by
    obtain ⟨i, w⟩ := st
    unfold deferred.GroupPasses.defer_extracted_loop1.body at body
    dsimp only at body
    obtain ⟨o, it', n, ⟨e, rfl⟩ | ⟨⟨x, entry⟩, e, rfl⟩⟩ := next_pair it
    · have body := (Straight.pass n _).symm.trans body
      exact .inl ⟨e, (ParseRun.same body).symm⟩
    · have body := (Straight.pass n _).symm.trans body
      refine .inr ⟨(x, entry), pairs it', it', ?_⟩
      cases x with
      | StrongUndef nm =>
        obtain ⟨b, state, body⟩ := ParseRun.bind_ok.mp body
        obtain ⟨kind, pick, body⟩ := ParseRun.bind_ok.mp body
        obtain ⟨o, call, body⟩ := ParseRun.bind_ok.mp body
        obtain ⟨m, called, body⟩ := ParseRun.bind_ok.mp body
        have called := opened called
        obtain ⟨d, add, body⟩ := ParseRun.bind_ok.mp body
        obtain ⟨a, b'⟩ := add_exact add
        refine ⟨(d.frontier, d.events), e, rfl, ⟨a, [(v, m, kind)], ⟨m, ⟨o, call, called⟩, ?_⟩, b'⟩, (ParseRun.same body).symm⟩
        rcases known state with rfl | ⟨rfl, k⟩
        · cases ParseRun.same pick; exact .inl rfl
        · cases ParseRun.same pick; exact .inr ⟨k, rfl⟩
      | Common nm =>
        obtain ⟨kind, made, body⟩ := ParseRun.bind_ok.mp body
        cases ParseRun.same made
        obtain ⟨d, add, body⟩ := ParseRun.bind_ok.mp body
        obtain ⟨a, b⟩ := add_exact add
        exact ⟨(d.frontier, d.events), e, rfl, ⟨a, _, rfl, b⟩, (ParseRun.same body).symm⟩
      | _ => exact ⟨(i, w), e, rfl, ⟨rfl, [], rfl, by simp⟩, (ParseRun.same body).symm⟩) _ (st := (i, w)) rfl run
  exact h
#print axioms defer_uses
end
end GroupNotes
