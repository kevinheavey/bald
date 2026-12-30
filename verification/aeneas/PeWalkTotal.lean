import PeWalkRun
import PeWalkRows

/-! A scope with one worker for a small graph, whose marks are a list. So what `PeWalkRun` assumes of a scope can hold: for each start there are jobs
as it asks. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc PeWalkStep PeWalkExpand PeWalkRun
namespace PeWalkTotal
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem turn {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} {r : Result β} (now : body x = ok (.cont y)) (rest : loop body y = r) : loop body x = r := by
  rw [loop, now]; simpa using rest

private theorem halt {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (now : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop, now]; simp

/-- What was asked and which symbols were noted. -/
structure Seen where
  log : Asked := []
  noted : List (Std.Usize × Std.Usize) := []

open Classical in
/-- A mark is new if nobody has asked for it and the walk didn't start with it. -/
noncomputable def marks (start : List Ref) (here : Std.Usize) : walk.Marks Seen where
  reach s n := let b := decide (n ∉ start ∧ (.node n, true) ∉ s.log); ok (b, ⟨s.log ++ [(.node n, b)], s.noted⟩)
  «name» s k := let b := decide ((.name (.id k), true) ∉ s.log); ok (b, ⟨s.log ++ [(.name (.id k), b)], s.noted⟩)
  symbol s i := let b := decide ((.name (.symbol here i), true) ∉ s.log); ok (b, ⟨s.log ++ [(.name (.symbol here i), b)], s.noted⟩)
  note s i := ok ⟨s.log, s.noted ++ [(here, i)]⟩
  note_loose s := ok s

omit [Foreign σ] [Calls σ] in
theorem logged (start : List Ref) (here : Std.Usize) : Logged (marks start here) here Seen.log Seen.noted where
  reach s n b s' h := by cases ok_injective h; exact ⟨rfl, rfl⟩
  «name» s k b s' h := by cases ok_injective h; exact ⟨rfl, rfl⟩
  symbol s i b s' h := by cases ok_injective h; exact ⟨rfl, rfl⟩
  note s i s' h := by cases ok_injective h; exact ⟨rfl, rfl⟩
  note_loose s s' h := by cases ok_injective h; exact ⟨rfl, rfl⟩

/-- What holds after any number of questions. `b` sections were in the stack at first, and `c` have left it. All sections are in `all`. -/
structure Fine (start all : List Ref) (b c : Nat) (s : Seen) (stack : Stack) : Prop where
  honest : ∀ m, (m, false) ∈ s.log → (m, true) ∈ s.log ∨ ∃ n ∈ start, m = .node n
  once : (start ++ fresh s.log).Nodup
  inside : ∀ n ∈ start ++ fresh s.log, n ∈ all
  size : stack.val.length + c = b + (fresh s.log).length
  known : ∀ n ∈ stack.val, n ∈ all

variable {start all : List Ref} {b c : Nat} {s : Seen} {stack : Stack} {here : Std.Usize}

omit [Foreign σ] [Calls σ] in
theorem mem_fresh {a : Asked} {n : Ref} : n ∈ fresh a ↔ (.node n, true) ∈ a := by
  simp only [fresh, List.mem_filterMap]
  constructor
  · rintro ⟨x, mem, e⟩
    split at e
    · cases e; exact mem
    · cases e
  · exact fun mem => ⟨_, mem, rfl⟩

omit [Foreign σ] [Calls σ] in
theorem Fine.short (h : Fine start all b c s stack) : stack.val.length + c ≤ b + all.length := by
  have := (h.once.subperm fun n mem => h.inside n mem).length_le
  have := h.size
  simp only [List.length_append] at *
  omega

omit [Foreign σ] [Calls σ] in
/-- A question about a name changes nothing else. -/
theorem Fine.ask (h : Fine start all b c s stack) (k : Key) (x : Bool) (is : x = false → (.name k, true) ∈ s.log) (noted) :
    Fine start all b c ⟨s.log ++ [(.name k, x)], noted⟩ stack := by
  have same : fresh (s.log ++ [(PeWalkMarks.Mark.name k, x)]) = fresh s.log := by simp [fresh]
  refine ⟨fun m mem => ?_, by simpa only [same] using h.once, by simpa only [same] using h.inside, by simpa only [same] using h.size, h.known⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact (h.honest m mem).imp_left (List.mem_append_left _)
  · cases List.mem_singleton.mp mem
    exact .inl (List.mem_append_left _ (is rfl))

omit [Foreign σ] [Calls σ] in
theorem push_total (h : Fine start all b c s stack) (small : b + all.length < 1000) {target : Option Ref} (known : ∀ n, target = some n → n ∈ all) :
    ∃ s' stack', walk.push (marks start here) s stack target = ok (s', stack') ∧ Fine start all b c s' stack' := by
  classical
  unfold walk.push
  cases target with
  | none => exact ⟨s, stack, rfl, h⟩
  | some n =>
    have inside := known n rfl
    by_cases new : n ∉ start ∧ (PeWalkMarks.Mark.node n, true) ∉ s.log
    · obtain ⟨stack', push, val⟩ := Straight.result (alloc.vec.Vec.push_spec stack n (by have := h.short; scalar_tac))
      refine ⟨⟨s.log ++ [(.node n, true)], s.noted⟩, stack', ?_, ?_⟩
      · simp [marks, new, push]
      · have more : fresh (s.log ++ [(PeWalkMarks.Mark.node n, true)]) = fresh s.log ++ [n] := by simp [fresh]
        refine ⟨fun m mem => ?_, ?_, ?_, ?_, fun m mem => ?_⟩
        · rcases List.mem_append.mp mem with mem | mem
          · exact (h.honest m mem).imp_left (List.mem_append_left _)
          · cases List.mem_singleton.mp mem
        · rw [more, ← List.append_assoc]
          refine List.nodup_append.mpr ⟨h.once, by simp, fun x hx y hy e => ?_⟩
          cases List.mem_singleton.mp hy
          subst e
          rcases List.mem_append.mp hx with hx | hx
          · exact new.1 hx
          · exact new.2 (mem_fresh.mp hx)
        · rw [more, ← List.append_assoc]
          intro m mem
          rcases List.mem_append.mp mem with mem | mem
          · exact h.inside m mem
          · rw [List.mem_singleton.mp mem]; exact inside
        · have := h.size
          rw [more, val]; simp; omega
        · rw [val] at mem
          rcases List.mem_append.mp mem with mem | mem
          · exact h.known m mem
          · rw [List.mem_singleton.mp mem]; exact inside
    · refine ⟨⟨s.log ++ [(.node n, false)], s.noted⟩, stack, ?_, ?_⟩
      · simp only [marks, new, decide_false, bind_ok]; rfl
      · have same : fresh (s.log ++ [(PeWalkMarks.Mark.node n, false)]) = fresh s.log := by simp [fresh]
        refine ⟨fun m mem => ?_, by simpa only [same] using h.once, by simpa only [same] using h.inside, by simpa only [same] using h.size, h.known⟩
        rcases List.mem_append.mp mem with mem | mem
        · exact (h.honest m mem).imp_left (List.mem_append_left _)
        · cases List.mem_singleton.mp mem
          by_cases there : n ∈ start
          · exact .inr ⟨n, there, rfl⟩
          · exact .inl (List.mem_append_left _ (by simpa [there] using new))

/-- **A small graph**: what the walk reads of it is there, and all that its sections lead to is in `all`. The names of others have no IDs. -/
structure Small {I : Type} (g : Setting σ I) (all : List Ref) : Prop where
  there : ∀ n ∈ all, ∃ o b, g.graph.objects.val[(object n).val]? = some o ∧ bald_coff.CoffObject.is_droppable_section o (number n) = ok b
  /-- Each relocation is for a name. -/
  names : ∀ n ∈ all, ∀ o, g.graph.objects.val[(object n).val]? = some o → ∀ i ∈ g.indices n, ∃ y t r, walk.symbol o i = ok (some y) ∧ y.storage_class.val = 2 ∧
    bald_coff.CoffObject.symbol_name o y = ok t ∧ bald_pe_gc_bindings.Bindings.resolve g.graph.bindings t = ok r ∧ ∀ m, r = some m → m ∈ all
  ids : ∀ n ∈ all, idsOf g.graph (object n) = none
  children : ∀ n ∈ all, ∀ p c, (p, c) ∈ (g.rows (object n)).val → ∃ m, bald_pe_write_types.InputSectionRef.from_indices_unchecked (object n) (UScalar.cast .Usize c) = ok m ∧ m ∈ all

theorem follow_total (h : Fine start all b c s stack) (small : b + all.length < 1000) {g : walk.Graph (σ := σ)} {o : bald_coff.CoffObject (σ := σ)} {i : Std.Usize} {y t r}
    (symbol : walk.symbol o i = ok (some y)) (shared : y.storage_class.val = 2) (named : bald_coff.CoffObject.symbol_name o y = ok t)
    (leads : bald_pe_gc_bindings.Bindings.resolve g.bindings t = ok r) (known : ∀ m, r = some m → m ∈ all) :
    ∃ s' stack', walk.Graph.follow (marks start here) g here o none i s stack = ok (.Ok (), s', stack') ∧ Fine start all b c s' stack' := by
  classical
  have two : y.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL := UScalar.eq_of_val_eq (by rw [shared]; simp [bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL])
  unfold walk.Graph.follow
  by_cases new : (PeWalkMarks.Mark.name (Key.symbol here i), true) ∉ s.log
  · have asked := h.ask (.symbol here i) true (by simp) (s.noted ++ [(here, i)])
    obtain ⟨s', stack', run, fine⟩ := push_total (here := here) asked small known
    refine ⟨s', stack', ?_, fine⟩
    simp only [show (marks start here).note s i = ok ⟨s.log, s.noted ++ [(here, i)]⟩ from rfl, walk.id, symbol, two, ite_true, bind_ok,
      show (marks start here).symbol ⟨s.log, s.noted ++ [(here, i)]⟩ i = ok (decide ((PeWalkMarks.Mark.name (Key.symbol here i), true) ∉ s.log), _) from rfl,
      new, decide_true, named, leads, run, uncurry_apply_pair, not_false_eq_true]
  · have asked := h.ask (.symbol here i) false (fun _ => by simpa using new) (s.noted ++ [(here, i)])
    refine ⟨_, stack, ?_, asked⟩
    simp only [show (marks start here).note s i = ok ⟨s.log, s.noted ++ [(here, i)]⟩ from rfl, walk.id, symbol, two, ite_true, bind_ok,
      show (marks start here).symbol ⟨s.log, s.noted ++ [(here, i)]⟩ i = ok (decide ((PeWalkMarks.Mark.name (Key.symbol here i), true) ∉ s.log), _) from rfl,
      new, decide_false, Bool.false_eq_true, ite_false, uncurry_apply_pair]

/-- The sections that go with one. -/
theorem children_total (h : Fine start all b c s stack) (small : b + all.length < 1000) {rows : Slice (Std.U32 × Std.U32)}
    (known : ∀ p c, (p, c) ∈ rows.val → ∃ m, bald_pe_write_types.InputSectionRef.from_indices_unchecked here (UScalar.cast .Usize c) = ok m ∧ m ∈ all) (si at_ : Std.Usize) :
    ∃ s' stack', walk.Graph.expand_loop0_loop0 (marks start here) at_ rows s stack here si = ok (s', stack') ∧ Fine start all b c s' stack' := by
  unfold walk.Graph.expand_loop0_loop0
  obtain ⟨k, hk⟩ : ∃ k, rows.val.length - at_.val = k := ⟨_, rfl⟩
  induction k generalizing at_ s stack with
  | zero =>
    refine ⟨s, stack, halt ?_, h⟩
    simp only [walk.Graph.expand_loop0_loop0.body]
    rw [show core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Std.U32)) rows at_ = ok none by
      simp [core.slice.Slice.get, List.getElem?_eq_none (show rows.val.length ≤ at_.val by omega)]]
    simp
  | succ k ih =>
    have inside : at_.val < rows.val.length := by omega
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Std.U32)) rows at_ = ok (some rows.val[at_.val]) := by
      simp [core.slice.Slice.get, List.getElem?_eq_getElem inside]
    obtain ⟨m, ref, mem⟩ := known rows.val[at_.val].1 rows.val[at_.val].2 (List.getElem_mem inside)
    by_cases same : (UScalar.cast .Usize rows.val[at_.val].1 : Std.Usize) = si
    · obtain ⟨s', stack', run, fine⟩ := push_total (here := here) h small (target := some m) (by rintro _ ⟨⟩; exact mem)
      obtain ⟨next, h1, h2, val⟩ := Straight.plusSize at_ 1#usize (by have := rows.property; simp; omega)
      obtain ⟨s2, stack2, rest, fine⟩ := ih fine next (by rw [val]; simp; omega)
      refine ⟨s2, stack2, turn ?_ rest, fine⟩
      simp only [walk.Graph.expand_loop0_loop0.body]
      rw [get]
      simp only [bind_ok, uncurry, lift, same, ite_true, ref, run, h1, h2]
    · refine ⟨s, stack, halt ?_, h⟩
      simp only [walk.Graph.expand_loop0_loop0.body]
      rw [get]
      simp only [bind_ok, uncurry, lift, same, ite_false]

variable {I : Type} {g : Setting σ I}

/-- **A section's turn returns.** -/
theorem expand_total (good : g.Good) (graph : Small g all) (h : Fine start all b c s stack) (small : b + all.length < 1000) {n : Ref} (mem : n ∈ all) :
    ∃ s' stack', walk.Graph.expand g.iterator (marks start (object n)) g.graph n (g.referred n) (g.rows (object n)) s stack = ok (.Ok (), s', stack') ∧
      Fine start all b c s' stack' := by
  obtain ⟨o, drop, ho, hdrop⟩ := graph.there n mem
  have loops : ∀ {iter : I} {is : List Std.Usize}, Yields g.iterator iter is → (∀ i ∈ is, i ∈ g.indices n) → ∀ {s stack}, Fine start all b c s stack →
      ∃ s' stack', walk.Graph.expand_loop0 g.iterator (marks start (object n)) g.graph iter (g.rows (object n)) s stack (object n) (number n) o none = ok (.Ok (), s', stack') ∧
        Fine start all b c s' stack' := by
    intro iter is yields
    unfold walk.Graph.expand_loop0
    induction yields with
    | nil next =>
      intro _ s stack h
      obtain ⟨at_, hat⟩ : ∃ at_, core.slice.Slice.partition_point (walk.Graph.expand.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairU32U32Bool g.iterator (marks start (object n)))
          (g.rows (object n)) (number n) = ok at_ := by
        obtain ⟨at_, run, _⟩ := Straight.result (core.slice.Slice.partition_point.spec
          (walk.Graph.expand.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairU32U32Bool g.iterator (marks start (object n)))
            (g.rows (object n)) (number n) (cut (g.rows (object n)).val (number n).val)
          (List.takeWhile_sublist _).length_le fun i hi => by
            have low := cut_exact (si := (number n).val) (good.sorted (object n)) i hi
            have same : (UScalar.cast .Usize (g.rows (object n)).val[i].1 : Std.Usize) < number n ↔ i < cut (g.rows (object n)).val (number n).val := by
              rw [← low]
              show (UScalar.cast .Usize (g.rows (object n)).val[i].1 : Std.Usize).val < (number n).val ↔ _
              rw [show (UScalar.cast .Usize (g.rows (object n)).val[i].1 : Std.Usize).val = (g.rows (object n)).val[i].1.val by simp]
            show walk.Graph.expand.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairU32U32Bool.call_mut g.iterator (marks start (object n)) (number n) (g.rows (object n)).val[i] = _
            unfold walk.Graph.expand.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairU32U32Bool.call_mut
            simp only [lift, bind_ok, uncurry]
            rw [decide_eq_decide.mpr same])
        exact ⟨at_, run⟩
      obtain ⟨s', stack', run, fine⟩ := children_total h small (graph.children n mem) (number n) at_
      refine ⟨s', stack', halt ?_, fine⟩
      simp only [walk.Graph.expand_loop0.body, next, bind_ok, uncurry, hat, run]
    | @cons _ _ i is next _ ih =>
      intro sub s stack h
      obtain ⟨y, t, r, h1, h2, h3, h4, h5⟩ := graph.names n mem o ho i (sub i (by simp))
      obtain ⟨s', stack', run, fine⟩ := follow_total (here := object n) h small h1 h2 h3 h4 h5
      obtain ⟨s2, stack2, rest, fine⟩ := ih (fun i hi => sub i (by simp [hi])) fine
      refine ⟨s2, stack2, turn ?_ rest, fine⟩
      simp only [walk.Graph.expand_loop0.body, next, bind_ok, uncurry, run, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨s', stack', run, fine⟩ := loops (good.yields n) (fun _ h => h) h
  refine ⟨s', stack', ?_, fine⟩
  have none_ := graph.ids n mem
  unfold idsOf at none_
  have at_ : Slice.index_usize g.graph.objects (object n) = ok o := by
    unfold Slice.index_usize
    rw [show g.graph.objects[object n]? = some o from ho]
  have loose : (if drop = true then (marks start (object n)).note_loose s else ok s) = ok s := by cases drop <;> rfl
  unfold walk.Graph.expand
  simp only [bald_pe_write_types.InputSectionRef.impl.object, bald_pe_write_types.InputSectionRef.impl.section, bald_pe_write_types.ObjectId.index,
    bald_pe_write_types.InputSectionId.index, bind_ok]
  refine (Straight.pass at_ _).trans ?_
  refine (Straight.pass (x := g.graph.bindings.symbol_ids.val[(object n).val]?) (by simp [core.slice.Slice.get, alloc.vec.Vec.deref, object]) _).trans ?_
  refine (Straight.pass (x := g.graph.bindings.symbol_ids.val[(object n).val]?) (by cases g.graph.bindings.symbol_ids.val[(object n).val]? <;> rfl) _).trans ?_
  refine (Straight.pass (x := none) (by rw [← none_]; cases g.graph.bindings.symbol_ids.val[(object n).val]? <;> rfl) _).trans ?_
  refine (Straight.pass hdrop _).trans ?_
  exact (Straight.pass loose _).trans run

/-- **A worker with a list for its marks does the whole graph**, and leaves nothing to others. -/
theorem visit_total (good : g.Good) (graph : Small g all) (small : b + all.length < 32) (h : Fine start all b c s stack) :
    ∃ s' c', walk.visit (worker g (marks start)) (s, []) stack = ok (s', []) ∧ Fine start all b c' s' (alloc.vec.Vec.new _) := by
  unfold walk.visit walk.visit_loop
  obtain ⟨k, hk⟩ : ∃ k, b + all.length - c = k := ⟨_, rfl⟩
  induction k generalizing s stack c with
  | zero =>
    have short := h.short
    have empty : stack.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨⟨o, rest⟩, popped⟩ : ∃ p, alloc.vec.Vec.pop stack = ok p := ⟨_, rfl⟩
    rcases PeWalkVisit.pop_ok popped with ⟨rfl, _⟩ | ⟨n, rfl, is⟩
    · refine ⟨s, c, halt ?_, h.honest, h.once, h.inside, by have := h.size; rw [empty] at this; simpa using this, by simp⟩
      simp only [walk.visit_loop.body, popped, bind_ok, uncurry]
    · rw [empty] at is; simp at is
  | succ k ih =>
    obtain ⟨⟨o, rest⟩, popped⟩ : ∃ p, alloc.vec.Vec.pop stack = ok p := ⟨_, rfl⟩
    rcases PeWalkVisit.pop_ok popped with ⟨rfl, empty⟩ | ⟨n, rfl, is⟩
    · refine ⟨s, c, halt ?_, h.honest, h.once, h.inside, by have := h.size; rw [empty] at this; simpa using this, by simp⟩
      simp only [walk.visit_loop.body, popped, bind_ok, uncurry]
    · have h1 : Fine start all b (c+1) s rest :=
        ⟨h.honest, h.once, h.inside, by have := h.size; rw [is] at this; simp at this; omega, fun m mem => h.known m (by rw [is]; simp [mem])⟩
      obtain ⟨s', stack', run, fine⟩ := expand_total good graph h1 (by omega) (h.known n (by rw [is]; simp))
      have few : stack'.val.length < 32 := by have := fine.short; omega
      obtain ⟨s2, c2, last, fine⟩ := ih fine (by omega)
      refine ⟨s2, c2, turn ?_ last, fine⟩
      have split_ : ¬ (alloc.vec.Vec.len stack' ≥ walk.SPLIT) := by
        show ¬ (walk.SPLIT).val ≤ (alloc.vec.Vec.len stack').val
        simp [walk.SPLIT, few]
      simp only [walk.visit_loop.body, popped, bind_ok, uncurry, worker, run, split_, ite_false]

/-- **So there is a scope with one job for each small graph.** The start is what the walk has marked before, once each. -/
theorem scope_exists (good : g.Good) (graph : Small g all) (small : start.length + all.length < 32) (once : start.Nodup) (sub : ∀ n ∈ start, n ∈ all) :
    ∃ j : Job Seen, Scope g (marks start) Seen.log start [j] := by
  obtain ⟨work, val⟩ : ∃ work : alloc.vec.Vec Ref, work.val = start := ⟨⟨.from start (by scalar_tac)⟩, Slice.from_val _ _⟩
  obtain ⟨s, _, run, fine⟩ := visit_total (b := start.length) (c := 0) (s := {}) (stack := work) good graph small
    ⟨by simp, by simpa [fresh] using once, by simpa [fresh] using sub, by simp [val, fresh], by rw [val]; exact sub⟩
  refine ⟨⟨{}, work, s, []⟩, fun j mem => ?_, fun n mem => ⟨_, List.mem_singleton_self _, by show n ∈ work.val; rw [val]; exact mem⟩, fun i j at_ b mem => ?_, fun j mem => ?_⟩
  · cases List.mem_singleton.mp mem; exact run
  · cases i with
    | zero => cases at_; cases mem
    | succ i => simp at at_
  · cases List.mem_singleton.mp mem
    refine ⟨s.log, rfl, fun m no => ?_⟩
    exact (fine.honest m no).imp_left fun yes => ⟨_, List.mem_singleton_self _, s.log, rfl, yes⟩

/-- **`children` returns** for the sections of one object, and lists only those. -/
theorem children_returns {kept : Slice Bool} {roles : Slice (Option bald_pe_comdat.Comdat)} (same : kept.val.length = roles.val.length) (small : roles.val.length < 1000) :
    ∃ rows, walk.children kept roles = ok rows ∧ ∀ p ∈ rows.val, p.2.val < roles.val.length := by
  have loops : ∀ (k n : Nat) (count : Std.Usize) (found : alloc.vec.Vec PeWalkRows.Pair), roles.val.length - n = k → count.val = n → found.val.length ≤ n → n ≤ roles.val.length →
      (∀ p ∈ found.val, p.2.val < roles.val.length) →
      ∃ rows, walk.children_loop ⟨⟨roles, n⟩, count⟩ kept found = ok rows ∧ ∀ p ∈ rows.val, p.2.val < roles.val.length := by
    intro k
    unfold walk.children_loop
    induction k with
    | zero =>
      intro n count found hk hn few top inside
      refine ⟨found, halt ?_, inside⟩
      have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter (Option bald_pe_comdat.Comdat)) ⟨⟨roles, n⟩, count⟩ =
          ok (none, ⟨⟨roles, n⟩, count⟩) := by
        unfold core.iter.adapters.enumerate.IteratorEnumerate.next
        rw [show (core.iter.traits.iterator.IteratorSliceIter (Option bald_pe_comdat.Comdat)).next ⟨roles, n⟩ = ok (none, ⟨roles, n⟩) by
          show core.slice.iter.IteratorSliceIter.next _ = _
          simp [core.slice.iter.IteratorSliceIter.next, show ¬ n < roles.val.length by omega]]
        simp
      simp only [walk.children_loop.body, next, bind_ok, uncurry]
    | succ k ih =>
      intro n count found hk hn few top inside
      have lt : n < roles.val.length := by omega
      obtain ⟨count', h1, h2, val⟩ := Straight.plusSize count 1#usize (by have := roles.property; simp; omega)
      have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter (Option bald_pe_comdat.Comdat)) ⟨⟨roles, n⟩, count⟩ =
          ok (some (count, roles.val[n]), ⟨⟨roles, n+1⟩, count'⟩) := by
        unfold core.iter.adapters.enumerate.IteratorEnumerate.next
        rw [show (core.iter.traits.iterator.IteratorSliceIter (Option bald_pe_comdat.Comdat)).next ⟨roles, n⟩ = ok (some roles.val[n], ⟨roles, n+1⟩) by
          show core.slice.iter.IteratorSliceIter.next _ = _
          simp [core.slice.iter.IteratorSliceIter.next, lt]; rfl]
        simp [h1]
      have more := fun found few inside => ih (n+1) count' found (by omega) (by rw [val]; simp; omega) few (by omega) inside
      have at_ : ∃ b, Slice.index_usize kept count = ok b := by
        unfold Slice.index_usize
        rw [show kept[count]? = some (kept.val[count.val]'(by omega)) from List.getElem?_eq_getElem _]
        exact ⟨_, rfl⟩
      obtain ⟨b, at_⟩ := at_
      have skip := more found (by omega) inside
      have take : ∀ i1 : Std.U32, ∃ found', alloc.vec.Vec.push found (i1, UScalar.cast .U32 count) = ok found' ∧ found'.val.length ≤ n+1 ∧
          ∀ p ∈ found'.val, p.2.val < roles.val.length := fun i1 => by
        obtain ⟨found', push, val⟩ := Straight.result (alloc.vec.Vec.push_spec found (i1, UScalar.cast .U32 count) (by scalar_tac))
        refine ⟨found', push, by rw [val]; simp; omega, fun p mem => ?_⟩
        rw [val] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact inside p mem
        · rw [List.mem_singleton.mp mem]
          simp only [UScalar.cast_val_eq, UScalarTy.numBits]
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
      have go : ∀ found', walk.children_loop.body kept ⟨⟨roles, n⟩, count⟩ found = ok (.cont (⟨⟨roles, n+1⟩, count'⟩, found')) → found'.val.length ≤ n+1 →
          (∀ p ∈ found'.val, p.2.val < roles.val.length) →
          ∃ rows, loop (fun (iter1, children1) => walk.children_loop.body kept iter1 children1) (⟨⟨roles, n⟩, count⟩, found) = ok rows ∧
            ∀ p ∈ rows.val, p.2.val < roles.val.length := fun found' now few inside => by
        obtain ⟨rows, rest, all⟩ := more found' few inside
        exact ⟨rows, turn now rest, all⟩
      have pair : ∀ p : bald_pe_write_types.InputSectionId, roles.val[n] = some (.Associative p) ∨ roles.val[n] = some (.LocalOnlyAssociative p) →
          ∃ rows, loop (fun (iter1, children1) => walk.children_loop.body kept iter1 children1) (⟨⟨roles, n⟩, count⟩, found) = ok rows ∧
            ∀ p ∈ rows.val, p.2.val < roles.val.length := fun p is => by
        cases b with
        | false =>
          refine go found ?_ (by omega) inside
          rcases is with is | is <;> simp only [walk.children_loop.body, next, bind_ok, uncurry, is, at_, Bool.false_eq_true, ite_false]
        | true =>
          obtain ⟨found', push, few, inside⟩ := take (UScalar.cast .U32 (UScalar.cast .Usize p : Std.Usize))
          refine go found' ?_ few inside
          rcases is with is | is <;> simp only [walk.children_loop.body, next, bind_ok, uncurry, is, at_, ite_true, bald_pe_write_types.InputSectionId.index, lift, push]
      cases is : roles.val[n] with
      | none => exact go found (by simp only [walk.children_loop.body, next, bind_ok, uncurry, is]) (by omega) inside
      | some role => cases role with
        | Associative p => exact pair p (.inl is)
        | LocalOnlyAssociative p => exact pair p (.inr is)
        | _ => exact go found (by simp only [walk.children_loop.body, next, bind_ok, uncurry, is]) (by omega) inside
  obtain ⟨found, run, inside⟩ := loops _ 0 0#usize (alloc.vec.Vec.new _) rfl rfl (by simp) (by omega) (by simp)
  obtain ⟨out, sort, perm, _⟩ := PeWalkRows.sorts found.slice
  refine ⟨⟨out⟩, ?_, fun p mem => inside p (perm.mem_iff.mp mem)⟩
  unfold walk.children
  refine (Straight.pass (x := (⟨roles, 0⟩ : core.slice.iter.Iter _)) rfl _).trans ?_
  refine (Straight.pass (x := (⟨⟨roles, 0⟩, 0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Option bald_pe_comdat.Comdat)))) rfl _).trans ?_
  refine (Straight.pass run _).trans ?_
  refine (Straight.pass (x := alloc.vec.Vec.deref_mut found) rfl _).trans ?_
  exact (Straight.pass sort _).trans rfl

#print axioms visit_total
#print axioms children_returns
#print axioms scope_exists
end PeWalkTotal
