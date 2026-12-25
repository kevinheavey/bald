import DropMap
import ParFold
import SegmentClaims

/-! `drop_defined_earlier` drops the references that a member of the segment serves, if that member comes first or is the one that asks.
`dropped_exact` says so for any way in which Rayon divides the work. -/
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline
open std.collections.hash.map (HashMap)
namespace DropDefined
open PartialLoop (bound got got_mut returns)
open DropMap (Firsts look same Lowers)
open SegmentClaims (Defining Defines Rose Dropped keep)
open DrainRun (Name)
open SeedNeeds (Table Entry)
open ServeStep (Member)
open AppendRows (Symbol)
open LoopWalk (Walk walk items pairs next_item next_pair)
variable {σ : Type} [Foreign σ] [Calls σ]
abbrev Adds := alloc.vec.Vec Entry × alloc.vec.Vec (Slice Std.U8 × bald_resolve_extract_types.WhyReferrer)
abbrev Item := Std.Usize × Std.Usize × Std.Usize

/-! ### The names that have risen -/
/-- The iterator goes on to the next reference to a name with a definition. -/
theorem risen_next (t : Table) : ∀ (l : List Entry) {it : core.slice.iter.Iter Entry} {o it'}, items it = l →
    bald_resolve_extract_speculate.Risen.Insts.CoreIterTraitsIteratorIteratorUsize.next_loop t it = ok (o, it') → match o with
      | none => ∀ q ∈ l, q.definition_state t = ok .None
      | some k => ∃ pre q, l = pre ++ q :: items it' ∧ (∀ x ∈ pre, x.definition_state t = ok .None) ∧ q.entry.key = ok k ∧ q.definition_state t ≠ ok .None := by
  intro l
  induction l with
  | nil =>
    intro it o it' e run
    unfold bald_resolve_extract_speculate.Risen.Insts.CoreIterTraitsIteratorIteratorUsize.next_loop at run
    rw [LoopWalk.unroll] at run
    obtain ⟨r, body, run⟩ := bound run
    unfold bald_resolve_extract_speculate.Risen.Insts.CoreIterTraitsIteratorIteratorUsize.next_loop.body at body
    rcases next_item it with ⟨_, n⟩ | ⟨x, it1, e', _⟩
    · have body := (Straight.pass n _).symm.trans body
      have body := (Straight.pass (x := core.ops.control_flow.ControlFlow.Break none) rfl _).symm.trans body
      have body := (Straight.pass (x := none) rfl _).symm.trans body
      cases same body
      cases same run
      simp
    · rw [e] at e'; cases e'
  | cons q l ih =>
    intro it o it' e run
    unfold bald_resolve_extract_speculate.Risen.Insts.CoreIterTraitsIteratorIteratorUsize.next_loop at run
    rw [LoopWalk.unroll] at run
    obtain ⟨r, body, run⟩ := bound run
    unfold bald_resolve_extract_speculate.Risen.Insts.CoreIterTraitsIteratorIteratorUsize.next_loop.body at body
    rcases next_item it with ⟨e', _⟩ | ⟨x, it1, e', n⟩
    · rw [e] at e'; cases e'
    · rw [e] at e'
      injection e' with e1 e2
      subst e1
      have body := (Straight.pass n _).symm.trans body
      have body := (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue q) rfl _).symm.trans body
      obtain ⟨d, state, body⟩ := bound body
      have state : q.definition_state t = ok d := state
      have body := (Straight.pass (SeedNeeds.differs d .None) _).symm.trans body
      by_cases c : d = .None
      · subst c
        have body := (ite_eq_right (by simp)).symm.trans body
        cases same body
        have h := ih e2.symm run
        cases o with
        | none => intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [exact state; exact h x hx]
        | some k =>
          obtain ⟨pre, y, a, b, rest⟩ := h
          exact ⟨q :: pre, y, by rw [a]; rfl, fun x hx => by rcases List.mem_cons.mp hx with rfl | hx <;> [exact state; exact b x hx], rest⟩
      · have body := (ite_eq_left (by simpa using c)).symm.trans body
        obtain ⟨k, key, body⟩ := bound body
        cases same body
        cases same run
        exact ⟨[], q, by rw [e2]; rfl, by simp, key, by rw [state]; exact fun h => c (same h)⟩

/-- What the iterator lists: the keys of the names with a definition. -/
theorem risen_list (t : Table) : ∀ (n : Nat) {it : core.slice.iter.Iter Entry} {acc ks : List Std.Usize}, (items it).length ≤ n →
    alloc.vec.FromIteratorVec.iterToList bald_resolve_extract_speculate.Risen.Insts.CoreIterTraitsIteratorIteratorUsize ⟨t, it⟩ acc = ok ks →
    ∀ k, k ∈ ks ↔ k ∈ acc ∨ ∃ q ∈ items it, q.entry.key = ok k ∧ q.definition_state t ≠ ok .None := by
  intro n
  induction n with
  | zero =>
    intro it acc ks small run k
    have none_ : items it = [] := List.length_eq_zero_iff.mp (by omega)
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    obtain ⟨⟨o, r⟩, next, run⟩ := bound run
    obtain ⟨⟨o', it'⟩, nxt, e⟩ := bound next
    cases same e
    have h := risen_next t _ none_ nxt
    cases o with
    | none => cases same run; simp [none_]
    | some x => obtain ⟨pre, q, e, _⟩ := h; simp at e
  | succ n ih =>
    intro it acc ks small run k
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    obtain ⟨⟨o, r⟩, next, run⟩ := bound run
    obtain ⟨⟨o', it'⟩, nxt, e⟩ := bound next
    cases same e
    have h := risen_next t _ rfl nxt
    cases o with
    | none =>
      cases same run
      rw [List.mem_reverse]
      exact ⟨.inl, fun h' => h'.elim id fun ⟨q, mq, _, no⟩ => (no (h q mq)).elim⟩
    | some x =>
      obtain ⟨pre, q, e, before, key, yes⟩ := h
      rw [ih (it := it') (by rw [e] at small; simp at small; omega) run k, e]
      constructor
      · rintro (h | ⟨y, my, rest⟩)
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr ⟨q, by simp, key, yes⟩
          · exact .inl h
        · exact .inr ⟨y, by simp [my], rest⟩
      · rintro (h | ⟨y, my, ky, sy⟩)
        · exact .inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_append.mp my with my | my
          · exact (sy (before y my)).elim
          · rcases List.mem_cons.mp my with rfl | my
            · cases same (key.symm.trans ky); exact .inl (by simp)
            · exact .inr ⟨y, my, ky, sy⟩
#print axioms risen_list

/-! ### The first definer of each name -/
section
variable {M : Type} (members : core.ops.function.Fn M Std.Usize (Option Member)) (m : M)

/-- A member at this position defines the name, which has risen. -/
def Sees (risen : List Std.Usize) (l : List Item) (k p : Std.Usize) : Prop := ∃ x ∈ l, x.1 = p ∧ Defines members m x.2.2 k ∧ k ∈ risen

/-- The map has a position for each name that these members define, and none is above a definer. -/
structure Right (risen : List Std.Usize) (l : List Item) (f : Firsts) : Prop where
  source : ∀ e ∈ f.entries, Sees members m risen l e.1 e.2
  low : ∀ k p, Sees members m risen l k p → ∃ q, look f k = some q ∧ q.val ≤ p.val

theorem right_none (risen : List Std.Usize) : Right members m risen [] ⟨[]⟩ := ⟨by simp, fun _ _ ⟨_, h, _⟩ => by cases h⟩

/-- What one row does to the map. -/
def RowStep (risen : List Std.Usize) (p : Std.Usize) (x : Symbol × Option Name) (a b : Firsts) : Prop :=
  (∃ e k, Defining x.1 ∧ x.2 = some e ∧ e.key = ok k ∧ k ∈ risen ∧ Lowers a k p b) ∨ (b = a ∧ ∀ e k, Defining x.1 → x.2 = some e → e.key = ok k → k ∉ risen)

theorem rows_all {risen : List Std.Usize} {p : Std.Usize} {l : List (Symbol × Option Name)} {a b : Firsts} (h : Walk (RowStep risen p) l a b) :
    (∀ e ∈ b.entries, e ∈ a.entries ∨ (e.2 = p ∧ e.1 ∈ risen ∧ ∃ x ∈ l, ∃ n, Defining x.1 ∧ x.2 = some n ∧ n.key = ok e.1)) ∧
      (∀ j q, look a j = some q → ∃ q', look b j = some q' ∧ q'.val ≤ q.val) ∧
      ∀ x ∈ l, ∀ n k, Defining x.1 → x.2 = some n → n.key = ok k → k ∈ risen → ∃ q, look b k = some q ∧ q.val ≤ p.val := by
  induction h with
  | nil => exact ⟨fun _ h => .inl h, fun _ q h => ⟨q, h, Nat.le_refl _⟩, by simp⟩
  | @cons x xs a c b one _ ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    rcases one with ⟨n, k, d, e, key, mk, low⟩ | ⟨rfl, none_⟩
    · refine ⟨fun y hy => ?_, fun j q h => ?_, fun y hy n' k' d' e' key' mk' => ?_⟩
      · rcases i1 y hy with h | ⟨r1, r2, z, mz, rest⟩
        · rcases low.source y h with h | rfl
          · exact .inl h
          · exact .inr ⟨rfl, mk, x, by simp, n, d, e, key⟩
        · exact .inr ⟨r1, r2, z, List.mem_cons_of_mem _ mz, rest⟩
      · obtain ⟨q1, h1, l1⟩ := low.rest j q h
        obtain ⟨q2, h2, l2⟩ := i2 j q1 h1
        exact ⟨q2, h2, Nat.le_trans l2 l1⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · cases Option.some.inj (e.symm.trans e')
          cases same (key.symm.trans key')
          obtain ⟨q1, h1, l1⟩ := low.here
          obtain ⟨q2, h2, l2⟩ := i2 _ _ h1
          exact ⟨q2, h2, Nat.le_trans l2 l1⟩
        · exact i3 y hy n' k' d' e' key' mk'
    · refine ⟨fun y hy => ?_, i2, fun y hy n' k' d' e' key' mk' => ?_⟩
      · rcases i1 y hy with h | ⟨r1, r2, z, mz, rest⟩
        · exact .inl h
        · exact .inr ⟨r1, r2, z, List.mem_cons_of_mem _ mz, rest⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact (none_ n' k' d' e' key' mk').elim
        · exact i3 y hy n' k' d' e' key' mk'

theorem defines_zip {row : Member} {i : Std.Usize} (call : members.call m i = ok (some row)) (k : Std.Usize) :
    Defines members m i k ↔ ∃ x ∈ row.1.val.zip row.2.2.val, ∃ n, Defining x.1 ∧ x.2 = some n ∧ n.key = ok k := by
  constructor
  · rintro ⟨row', call', r, x, e, h1, d, h2, key⟩
    cases same (call.symm.trans call')
    refine ⟨(x, some e), List.mem_iff_getElem?.mpr ⟨r, by rw [List.getElem?_zip_eq_some]; exact ⟨h1, h2⟩⟩, e, d, rfl, key⟩
  · rintro ⟨⟨x, o⟩, mx, e, d, rfl, key⟩
    obtain ⟨r, h⟩ := List.mem_iff_getElem?.mp mx
    rw [List.getElem?_zip_eq_some] at h
    exact ⟨row, call, r, x, e, h.1, d, h.2, key⟩

theorem contains_means {s : std.collections.hash.set.HashSet Std.Usize} {k : Std.Usize} {b : Bool}
    (run : std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize s k = ok b) : b = true ↔ k ∈ s.keys := by
  have h := same ((std.collections.hash.set.HashSet.contains.spec (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize s k id (fun _ _ => rfl) fun x => DropMap.eq_size x k).symm.trans run)
  rw [← h]
  exact (@decide_eq_true_iff _ (_)).trans (by rw [List.map_id])

/-- `fold` takes one member more into account. -/
theorem item_exact {hs : std.collections.hash.set.HashSet Std.Usize} {l : List Item} {a b : Firsts} {x : Item} (right : Right members m hs.keys l a)
    (run : bald_resolve_extract_speculate.drop_defined_earlier.closure_1.Insts.CoreOpsFunctionFnPairHashMapUsizeUsizeFxBuildHasherGlobalPairUsizeShared8PairUsizeUsizeHashMapUsizeUsizeFxBuildHasherGlobal.call members (m, hs) (a, x) = ok b) :
    Right members m hs.keys (l ++ [x]) b := by
  obtain ⟨p, off, i⟩ := x
  unfold bald_resolve_extract_speculate.drop_defined_earlier.closure_1.Insts.CoreOpsFunctionFnPairHashMapUsizeUsizeFxBuildHasherGlobalPairUsizeShared8PairUsizeUsizeHashMapUsizeUsizeFxBuildHasherGlobal.call at run
  obtain ⟨o, call, run⟩ := bound run
  have old {k q} (h : Sees members m hs.keys l k q) : Sees members m hs.keys (l ++ [(p, off, i)]) k q := by
    obtain ⟨x, mx, rest⟩ := h; exact ⟨x, List.mem_append_left _ mx, rest⟩
  cases o with
  | none =>
    cases same run
    refine ⟨fun e he => old (right.source e he), fun k q ⟨x, mx, h⟩ => ?_⟩
    rcases List.mem_append.mp mx with mx | mx
    · exact right.low k q ⟨x, mx, h⟩
    · cases List.mem_singleton.mp mx
      obtain ⟨-, ⟨row, call', _⟩, -⟩ := h
      cases same (call.symm.trans call')
  | some row =>
    obtain ⟨symbols, meta_, resolved⟩ := row
    dsimp only at run
    have run := (Straight.pass (x := (⟨symbols, 0⟩ : core.slice.iter.Iter Symbol)) rfl _).symm.trans run
    have run := (Straight.pass (LoopWalk.zipped symbols resolved) _).symm.trans run
    unfold bald_resolve_extract_speculate.drop_defined_earlier.closure_1.Insts.CoreOpsFunctionFnPairHashMapUsizeUsizeFxBuildHasherGlobalPairUsizeShared8PairUsizeUsizeHashMapUsizeUsizeFxBuildHasherGlobal.call_loop at run
    obtain ⟨b', steps, rfl⟩ := walk pairs id (RowStep hs.keys p) (fun it f r body => by
      unfold bald_resolve_extract_speculate.drop_defined_earlier.closure_1.Insts.CoreOpsFunctionFnPairHashMapUsizeUsizeFxBuildHasherGlobalPairUsizeShared8PairUsizeUsizeHashMapUsizeUsizeFxBuildHasherGlobal.call_loop.body at body
      dsimp only at body
      obtain ⟨o, it', n, ⟨e, rfl⟩ | ⟨⟨s, entry⟩, e, rfl⟩⟩ := next_pair it
      · have body := (Straight.pass n _).symm.trans body
        exact .inl ⟨e, (same body).symm⟩
      · have body := (Straight.pass n _).symm.trans body
        refine .inr ⟨(s, entry), pairs it', it', ?_⟩
        obtain ⟨c, kind, body⟩ := bound body
        have kind : c = true ↔ Defining s := by cases s <;> cases same kind <;> simp [Defining]
        cases c with
        | false => exact ⟨f, e, rfl, .inr ⟨rfl, fun _ _ d => by simpa using kind.mpr d⟩, (same body).symm⟩
        | true =>
          have def_ := kind.mp rfl
          have body := (ite_eq_left rfl).symm.trans body
          cases entry with
          | none => exact ⟨f, e, rfl, .inr ⟨rfl, fun _ _ _ h => by cases h⟩, (same body).symm⟩
          | some er =>
            obtain ⟨k, key, body⟩ := bound body
            have key : er.key = ok k := key
            obtain ⟨c, has, body⟩ := bound body
            have has := contains_means has
            cases c with
            | false =>
              refine ⟨f, e, rfl, .inr ⟨rfl, fun n' k' _ h1 h2 => ?_⟩, (same body).symm⟩
              cases Option.some.inj h1
              cases same (key.symm.trans h2)
              exact fun h => by simpa using has.mpr h
            | true =>
              have body := (ite_eq_left rfl).symm.trans body
              obtain ⟨⟨_, back⟩, h1, body⟩ := bound body
              obtain ⟨⟨_, back1⟩, h2, body⟩ := bound body
              obtain ⟨⟨_, back2⟩, h3, body⟩ := bound body
              exact ⟨_, e, rfl, .inl ⟨er, k, def_, rfl, key, has.mp rfl, DropMap.lowers _ p (fun v r h => by
                obtain ⟨w, h, e⟩ := bound h
                cases same h; cases same e; rfl) h1 h2 h3⟩, (same body).symm⟩) _ (st := a) rfl run
    obtain ⟨r1, r2, r3⟩ := rows_all steps
    have zip_ : pairs ⟨⟨symbols, 0⟩, ⟨resolved, 0⟩⟩ = symbols.val.zip resolved.val := rfl
    rw [zip_] at r1 r3
    refine ⟨fun e he => ?_, fun k q ⟨x, mx, h⟩ => ?_⟩
    · rcases r1 e he with h | ⟨h1, h2, h3⟩
      · exact old (right.source e h)
      · exact ⟨(p, off, i), by simp, h1.symm, (defines_zip members m call _).mpr h3, h2⟩
    · rcases List.mem_append.mp mx with mx | mx
      · obtain ⟨q1, h1, l1⟩ := right.low k q ⟨x, mx, h⟩
        obtain ⟨q2, h2, l2⟩ := r2 k q1 h1
        exact ⟨q2, h2, Nat.le_trans l2 l1⟩
      · cases List.mem_singleton.mp mx
        obtain ⟨rfl, d, mk⟩ := h
        obtain ⟨y, my, n, d1, d2, d3⟩ := (defines_zip members m call _).mp d
        exact r3 y my n k d1 d2 d3 mk
#print axioms item_exact

theorem chain {l : List (Std.Usize × Std.Usize)} {a b : Firsts} (h : Walk (fun x a b => Lowers a x.1 x.2 b) l a b) :
    (∀ e ∈ b.entries, e ∈ a.entries ∨ e ∈ l) ∧ (∀ j q, look a j = some q → ∃ q', look b j = some q' ∧ q'.val ≤ q.val) ∧ ∀ e ∈ l, ∃ q, look b e.1 = some q ∧ q.val ≤ e.2.val := by
  induction h with
  | nil => exact ⟨fun _ h => .inl h, fun _ q h => ⟨q, h, Nat.le_refl _⟩, by simp⟩
  | @cons x xs a c b one _ ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨fun e he => ?_, fun j q h => ?_, fun e he => ?_⟩
    · rcases i1 e he with h | h
      · rcases one.source e h with h | rfl
        · exact .inl h
        · exact .inr (by simp)
      · exact .inr (List.mem_cons_of_mem _ h)
    · obtain ⟨q1, h1, l1⟩ := one.rest j q h
      obtain ⟨q2, h2, l2⟩ := i2 j q1 h1
      exact ⟨q2, h2, Nat.le_trans l2 l1⟩
    · rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨q1, h1, l1⟩ := one.here
        obtain ⟨q2, h2, l2⟩ := i2 _ _ h1
        exact ⟨q2, h2, Nat.le_trans l2 l1⟩
      · exact i3 e he

/-- `reduce` joins the maps of neighbours. -/
theorem merge_exact {risen : List Std.Usize} {l r : List Item} {a b c : Firsts} (ra : Right members m risen l a) (rb : Right members m risen r b)
    (run : bald_resolve_extract_speculate.drop_defined_earlier.closure_2.Insts.CoreOpsFunctionFnPairHashMapUsizeUsizeFxBuildHasherGlobalHashMapUsizeUsizeFxBuildHasherGlobalHashMapUsizeUsizeFxBuildHasherGlobal.call (M := M) members () (a, b) = ok c) :
    Right members m risen (l ++ r) c := by
  unfold bald_resolve_extract_speculate.drop_defined_earlier.closure_2.Insts.CoreOpsFunctionFnPairHashMapUsizeUsizeFxBuildHasherGlobalHashMapUsizeUsizeFxBuildHasherGlobalHashMapUsizeUsizeFxBuildHasherGlobal.call at run
  obtain ⟨it, start, run⟩ := bound run
  cases same start
  have perm := (core.slice.Slice.ties b.entries).property
  generalize (core.slice.Slice.ties b.entries).val = es at run perm
  unfold bald_resolve_extract_speculate.drop_defined_earlier.closure_2.Insts.CoreOpsFunctionFnPairHashMapUsizeUsizeFxBuildHasherGlobalHashMapUsizeUsizeFxBuildHasherGlobalHashMapUsizeUsizeFxBuildHasherGlobal.call_loop at run
  obtain ⟨c', steps, e⟩ := walk (It := List (Std.Usize × Std.Usize)) id id (fun x a b => Lowers a x.1 x.2 b) (fun it f r body => by
    unfold bald_resolve_extract_speculate.drop_defined_earlier.closure_2.Insts.CoreOpsFunctionFnPairHashMapUsizeUsizeFxBuildHasherGlobalHashMapUsizeUsizeFxBuildHasherGlobalHashMapUsizeUsizeFxBuildHasherGlobal.call_loop.body at body
    dsimp only at body
    cases it with
    | nil =>
      have body := (Straight.pass (x := (none, [])) rfl _).symm.trans body
      exact .inl ⟨rfl, (same body).symm⟩
    | cons x it =>
      have body := (Straight.pass (x := (some x, it)) rfl _).symm.trans body
      obtain ⟨⟨_, back⟩, h1, body⟩ := bound body
      obtain ⟨⟨_, back1⟩, h2, body⟩ := bound body
      obtain ⟨⟨_, back2⟩, h3, body⟩ := bound body
      exact .inr ⟨x, it, it, _, rfl, rfl, DropMap.lowers _ x.2 (fun v r h => by
        obtain ⟨w, h, e⟩ := bound h
        cases same h; cases same e; rfl) h1 h2 h3, (same body).symm⟩) es (st := a) rfl run
  obtain rfl : c' = c := e.symm
  have all := chain steps
  obtain ⟨a1, a2, a3⟩ := all
  refine ⟨fun e he => ?_, fun k p ⟨x, mx, h⟩ => ?_⟩
  · rcases a1 e he with h | h
    · obtain ⟨x, mx, rest⟩ := ra.source e h; exact ⟨x, List.mem_append_left _ mx, rest⟩
    · obtain ⟨x, mx, rest⟩ := rb.source e (perm.mem_iff.mp h); exact ⟨x, List.mem_append_right _ mx, rest⟩
  · rcases List.mem_append.mp mx with mx | mx
    · obtain ⟨q1, h1, l1⟩ := ra.low k p ⟨x, mx, h⟩
      obtain ⟨q2, h2, l2⟩ := a2 k q1 h1
      exact ⟨q2, h2, Nat.le_trans l2 l1⟩
    · obtain ⟨q1, h1, l1⟩ := rb.low k p ⟨x, mx, h⟩
      obtain ⟨q2, h2, l2⟩ := a3 (k, q1) (perm.mem_iff.mpr (DropMap.look_mem h1))
      exact ⟨q2, h2, Nat.le_trans l2 l1⟩
#print axioms merge_exact
end
end DropDefined
