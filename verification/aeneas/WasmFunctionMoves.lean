import WasmMemoryTypes
import WasmSymbolMap
import OverflowMode

/-! If layout puts functions before the others, symbols get the new numbers of their functions. An import keeps its number, a function of an object
gets the one that `renumber_ok` is about, and what the linker made for a missing function moves with the others of its kind. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_types PartialLoop
open WasmSymbolMap (Ready look ok_inj Key step_of slice_ok minus)
namespace WasmFunctionMoves
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Values := bald_wasm_memory_types.bald_wasm_values.values.SymbolValues
abbrev Objects := Slice (bald_wasm_memory_types.bald_wasm_object.object.Object (σ := σ))
abbrev Table := List (List (Option Std.U32))

/-- The table, in the translation that `WasmSymbolMap` is about. -/
def up (v : Values) : _root_.bald_wasm_values.values.SymbolValues := ⟨v.entries, v.maximum⟩

theorem insert_ok {v : Values} (ready : Ready (up v)) (k : Key) (x : Std.U64) :
    Gives (bald_wasm_memory_types.bald_wasm_values.values.SymbolValues.insert v k x) fun r =>
      Ready (up r.2) ∧ look (up r.2) k = some x ∧ ∀ q, q ≠ k → look (up r.2) q = look (up v) q := by
  intro r h
  refine WasmSymbolMap.insert_ok ready k x (r.1, up r.2) ?_
  obtain ⟨o, i⟩ := k
  unfold bald_wasm_memory_types.bald_wasm_values.values.SymbolValues.insert at h
  obtain ⟨⟨s, back⟩, h1, h⟩ := bound h
  obtain ⟨⟨old, set⟩, h2, h⟩ := bound h
  obtain ⟨⟨marks, present⟩, h3, h⟩ := bound h
  obtain ⟨⟨rows, last⟩, h4, h⟩ := bound h
  obtain ⟨answer, h5, h⟩ := bound h
  cases ok_inj h
  unfold _root_.bald_wasm_values.values.SymbolValues.insert
  exact step_of h1 (step_of h2 (step_of h3 (step_of h4 (step_of h5 rfl))))

theorem get_ok {v : Values} (ready : Ready (up v)) (k : Key) {r} (h : bald_wasm_memory_types.bald_wasm_values.values.SymbolValues.get v k = ok r) :
    r = look (up v) k := by
  have same : bald_wasm_memory_types.bald_wasm_values.values.SymbolValues.get v k = _root_.bald_wasm_values.values.SymbolValues.get (up v) k := rfl
  rw [same, WasmSymbolMap.get_ok ready] at h
  exact (ok_inj h).symm

/-- The number of a function that the linker made, if it has one. -/
def wide (n : Option Std.U32) : Option Std.U64 := n.map (UScalar.cast .U64)

theorem wide_ok {n : Option Std.U32} {r : Option Std.U64}
    (h : core.option.Option.map P.Insts.CoreOpsFunctionFnOnceTupleU32U64 n (fun i => ok (core.convert.num.FromU64U32.from i)) = ok r) : r = wide n := by
  cases n with
  | none => simpa [core.option.Option.map, wide, eq_comm] using h
  | some n =>
    have h := (by simpa [core.option.Option.map, P.Insts.CoreOpsFunctionFnOnceTupleU32U64, P.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once] using h :
      some (core.convert.num.FromU64U32.from n) = r)
    rw [← h]; rfl

/-- Where a function of the linker's own is that a symbol has under number `old`: what calls the constructors, what sets up a thread, or one of the stubs. -/
inductive Went (p : ProvisionalFunctions) (new : FinalFunctions) (stubs : Std.U32) (called : Str) (old : Std.U64) : Option Std.U64 → Prop
  | ctors : old.val = p.ctors_id.val → called = toStr "__wasm_call_ctors" → Went p new stubs called old (wide new.ctors_id)
  | tls {id} : p.tls_id = some id → old.val = id.val → called = toStr "__wasm_init_tls" → Went p new stubs called old (wide new.tls_id)
  | stub {j x} : j < stubs.val → old.val = p.weak_start.val+j → x.val = new.weak_start.val+j → Went p new stubs called old (some x)
  | stays : old.val < p.weak_start.val ∨ p.weak_start.val+stubs.val ≤ old.val → Went p new stubs called old none

theorem plus {a b c : Std.U64} (room : a.val+b.val < 2^64) (h : a + b = ok c ∨ lift (Std.U64.wrapping_add a b) = ok c) : c.val = a.val+b.val := by
  obtain ⟨v, add, eq⟩ := Wasm.Cut.returned (Std.U64.add_spec (x := a) (y := b) (by scalar_tac))
  rcases h with h | h
  · rw [← ok_inj (add.symm.trans h)]; exact eq
  · rw [← ok_inj h, ← eq]
    exact congrArg UScalar.val (OverflowMode.add64 add).2

theorem less {a b c : Std.U64} (le : b.val ≤ a.val) (h : a - b = ok c ∨ lift (Std.U64.wrapping_sub a b) = ok c) : c.val = a.val-b.val := by
  obtain ⟨v, sub, eq⟩ := Wasm.Cut.returned (Std.U64.sub_spec (x := a) (y := b) le)
  have eq : v.val = a.val-b.val := by have := eq.1; omega
  rcases h with h | h
  · rw [← ok_inj (sub.symm.trans h)]; exact eq
  · have spec := UScalar.sub_equiv a b
    rw [sub] at spec
    have : v = c := ((UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm).symm.trans (ok_inj h)
    rw [← this]; exact eq

theorem widened {n : Std.U32} {x : Std.U64} (h : lift (core.convert.num.FromU64U32.from n) = ok x) : x.val = n.val := by rw [← ok_inj h]; simp

set_option hygiene false in
/-- The question whether `old` is a stub, which the translation asks in several places. -/
macro "stub_or_not" : tactic => `(tactic| (
  split
  next first =>
    refine Gives.step fun i1 h1 => Gives.step fun i2 h2 => ?_
    have h1 := widened h1
    have h2 := plus (a := stub) (b := i1) (by scalar_tac) (by first | exact .inl h2 | exact .inr h2)
    have first : stub.val ≤ old.val := first
    split
    next last =>
      refine Gives.step fun i3 h3 => Gives.step fun i4 h4 => Gives.step fun i5 h5 => Gives.ret ?_
      have last : old.val < i2.val := last
      have h3 := less (a := old) (b := stub) first (by first | exact .inl h3 | exact .inr h3)
      have h4 := widened h4
      have h5 := plus (a := i3) (b := i4) (by scalar_tac) (by first | exact .inl h5 | exact .inr h5)
      exact .stub (j := old.val-p.weak_start.val) (by omega) (by omega) (by omega)
    next last =>
      have last : ¬ old.val < i2.val := last
      exact Gives.ret (.stays (.inr (by omega)))
  next first =>
    have first : ¬ stub.val ≤ old.val := first
    exact Gives.ret (.stays (.inl (by omega)))))

theorem text_ok {a b : Str} {r : Bool} (h : core.str.traits.PartialEqStr.eq a b = ok r) : r = decide (a = b) := by
  by_cases e : a = b <;> simp_all [core.str.traits.PartialEqStr.eq]

theorem moved_ok (p : ProvisionalFunctions) (new : FinalFunctions) (stubs : Std.U32) (called : Str) (old : Std.U64) :
    Gives (ProvisionalFunctions.moved p new stubs called old) (Went p new stubs called old) := by
  unfold ProvisionalFunctions.moved
  refine Gives.step fun stub hs => Gives.step fun ctors hc => ?_
  have hs := widened hs
  have hc := widened hc
  -- Whether it is the function that sets up a thread.
  have thread : ∀ {b}, core.option.Option.is_some_and ProvisionalFunctions.moved.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool p.tls_id old = ok b → b = true →
      ∃ id, p.tls_id = some id ∧ old.val = id.val := by
    intro b h yes
    subst yes
    cases e : p.tls_id with
    | none => rw [e] at h; simp at h
    | some id =>
      rw [e] at h
      refine ⟨id, rfl, ?_⟩
      have h : (do let i ← lift (core.convert.num.FromU64U32.from id); ok (decide (old = i))) = ok true := h
      obtain ⟨i, hi, h⟩ := bound h
      have : old = i := by simpa using h
      rw [this, widened hi]
  split
  next at_ =>
    refine Gives.step fun b hb => ?_
    have hb := text_ok hb
    split
    next yes =>
      intro r h
      rw [wide_ok h]
      exact .ctors (by rw [at_, hc]) (by simpa [yes] using hb.symm)
    · refine Gives.step fun b1 h1 => ?_
      split
      next yes =>
        obtain ⟨id, a, b⟩ := thread h1 yes
        refine Gives.step fun b2 h2 => ?_
        have h2 := text_ok h2
        split
        next yes =>
          intro r h
          rw [wide_ok h]
          exact .tls a b (by simpa [yes] using h2.symm)
        · stub_or_not
      · stub_or_not
  · refine Gives.step fun b1 h1 => ?_
    split
    next yes =>
      obtain ⟨id, a, b⟩ := thread h1 yes
      refine Gives.step fun b2 h2 => ?_
      have h2 := text_ok h2
      split
      next yes =>
        intro r h
        rw [wide_ok h]
        exact .tls a b (by simpa [yes] using h2.symm)
      · stub_or_not
    · stub_or_not

/-- The symbol, and the object that it is in. -/
def Symbol (objects : Objects (σ := σ)) (r : Key) (o : bald_wasm_memory_types.bald_wasm_object.object.Object (σ := σ)) (s : bald_wasm_memory_types.bald_wasm_object.object.Symbol) : Prop :=
  objects.val[r.1.val]? = some o ∧ o.symbols.val[r.2.val]? = some s

/-- What a function symbol with number `old` gets, if anything. `ids` has the new numbers of the objects' functions. -/
def Moves (p : ProvisionalFunctions) (new : FinalFunctions) (stubs : Std.U32) (objects : Objects (σ := σ)) (ids : Table) (r : Key) (old : Std.U64) (d : Option Std.U64) : Prop :=
  ∃ o s, Symbol objects r o s ∧ s.kind = 0#u8 ∧
    (bald_wasm_memory_types.bald_wasm_object.object.Symbol.undefined s = ok true ∧ Went p new stubs s.name old d ∨
      bald_wasm_memory_types.bald_wasm_object.object.Symbol.undefined s = ok false ∧
        (o.imports.val.length ≤ s.index.val → ∃ n, (ids[r.1.val]?).bind (·[s.index.val-o.imports.val.length]?) = some n ∧ d = wide n))

/-- A symbol of a function. -/
def Function (objects : Objects (σ := σ)) (r : Key) : Prop := ∃ o s, Symbol objects r o s ∧ s.kind = 0#u8

/-- **Each symbol of a function goes along with it.** Others keep what they had. -/
theorem moves_ok (p : ProvisionalFunctions) (new : FinalFunctions) (stubs : Std.U32) (objects : Objects (σ := σ)) (symbols : Slice Key) (ids : Table)
    (once : symbols.val.Nodup) {v : Values} (ready : Ready (up v)) :
    Gives (ProvisionalFunctions.move_symbols p new stubs objects symbols ids v) fun w => Ready (up w) ∧
      (∀ r ∈ symbols.val, Function objects r → ∀ old, look (up v) r = some old → ∃ d, Moves p new stubs objects ids r old d ∧ look (up w) r = d.or (some old)) ∧
      ∀ r, (r ∉ symbols.val ∨ ¬ Function objects r ∨ look (up v) r = none) → look (up w) r = look (up v) r := by
  unfold ProvisionalFunctions.move_symbols
  refine Gives.step fun it iter => ?_
  cases ok_inj iter
  unfold ProvisionalFunctions.move_symbols_loop
  refine Gives.loops (inv := fun x => x.1.slice = symbols ∧ Ready (up x.2) ∧
      (∀ (j : Nat) r, j < x.1.i → symbols.val[j]? = some r → Function objects r → ∀ old, look (up v) r = some old →
        ∃ d, Moves p new stubs objects ids r old d ∧ look (up x.2) r = d.or (some old)) ∧
      ∀ r, ((∀ j < x.1.i, symbols.val[j]? ≠ some r) ∨ ¬ Function objects r ∨ look (up v) r = none) → look (up x.2) r = look (up v) r) ?_
    ⟨rfl, ready, by simp, fun _ _ => rfl⟩
  rintro ⟨it, w⟩ ⟨slice, ready, done, kept⟩
  simp only at slice ready done kept
  unfold ProvisionalFunctions.move_symbols_loop.body
  refine Gives.step fun ⟨o, it1⟩ next => ?_
  obtain ⟨slice', ends, more⟩ := next_element _ next
  cases o with
  | none =>
    have over := (ends rfl).1
    rw [slice] at over
    refine Gives.ret ⟨ready, fun r mem => ?_, fun r out => kept r (out.imp_left fun out j _ at' => out (List.mem_of_getElem? at'))⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
    exact done j r (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 over) hj
  | some r =>
    obtain ⟨here, moved⟩ := more _ rfl
    rw [slice] at here
    simp only at slice' moved
    have fresh : ∀ j < it.i, symbols.val[j]? ≠ some r := by
      intro j lt at'
      obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.mp at'
      obtain ⟨_, b⟩ := List.getElem?_eq_some_iff.mp here
      exact absurd (once.getElem_inj_iff.mp (a.trans b.symm)) (Nat.ne_of_lt lt)
    have had := kept r (.inl fresh)
    -- What is known after this symbol, if it has the right number then.
    have finish : ∀ w1 : Values, Ready (up w1) → (Function objects r → ∀ old, look (up v) r = some old → ∃ d, Moves p new stubs objects ids r old d ∧ look (up w1) r = d.or (some old)) →
        (¬ Function objects r ∨ look (up v) r = none → look (up w1) r = look (up v) r) → (∀ q, q ≠ r → look (up w1) q = look (up w) q) →
        it1.slice = symbols ∧ Ready (up w1) ∧
        (∀ (j : Nat) r, j < it1.i → symbols.val[j]? = some r → Function objects r → ∀ old, look (up v) r = some old →
          ∃ d, Moves p new stubs objects ids r old d ∧ look (up w1) r = d.or (some old)) ∧
        ∀ r, ((∀ j < it1.i, symbols.val[j]? ≠ some r) ∨ ¬ Function objects r ∨ look (up v) r = none) → look (up w1) r = look (up v) r := by
      intro w1 ready1 this_ same others
      refine ⟨slice'.trans slice, ready1, fun j q lt at' => ?_, fun q out => ?_⟩
      · by_cases e : q = r
        · subst e; exact this_
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (moved ▸ lt)) with l | l
          · rw [others q e]; exact done j q l at'
          · subst l; exact absurd (Option.some.inj (at'.symm.trans here)) e
      · by_cases e : q = r
        · subst e
          rcases out with out | out
          · exact absurd here (out it.i (by omega))
          · exact same out
        · rw [others q e]; exact kept q (out.imp_left fun out j lt => out j (by omega))
    refine Gives.step fun ob ho => Gives.step fun s hs => ?_
    have ho := slice_ok ho
    have hs := got _ hs
    have sym : Symbol objects r ob s := ⟨ho, hs⟩
    have only_ : Function objects r → s.kind = 0#u8 := by
      rintro ⟨o', s', a, b⟩
      cases ho.symm.trans a.1
      cases hs.symm.trans a.2
      exact b
    split
    next other =>
      have other : ¬ s.kind = 0#u8 := by simpa using other
      exact Gives.ret (finish w ready (fun f => absurd (only_ f) other) (fun _ => had) fun _ _ => rfl)
    next kind =>
      have kind : s.kind = 0#u8 := UScalar.eq_of_val_eq (by simpa using kind)
      refine Gives.step fun found look_ => ?_
      have look_ := get_ok ready r look_
      rw [had] at look_
      cases found with
      | none => exact Gives.ret (finish w ready (fun _ old h => by rw [← look_] at h; cases h) (fun _ => had) fun _ _ => rfl)
      | some old =>
        refine Gives.step fun u und => Gives.step fun d run => ?_
        have moves : Moves p new stubs objects ids r old d := by
          refine ⟨ob, s, sym, kind, ?_⟩
          cases u with
          | true => exact .inl ⟨und, moved_ok p new stubs s.name old _ run⟩
          | false =>
            refine .inr ⟨und, fun le => ?_⟩
            obtain ⟨row, hrow, run⟩ := bound run
            obtain ⟨i2, cast, run⟩ := bound run
            obtain ⟨i4, sub, run⟩ := bound run
            obtain ⟨n, cell, run⟩ := bound run
            have i2_ : i2.val = s.index.val := by rw [← ok_inj cast]; simp
            have len : (alloc.vec.Vec.len ob.imports).val = ob.imports.val.length := by simp
            have i4_ := minus (a := i2) (b := alloc.vec.Vec.len ob.imports) (by rw [len, i2_]; exact le) (by first | exact .inl sub | exact .inr sub)
            rw [len, i2_] at i4_
            have cell := slice_ok cell
            rw [i4_] at cell
            refine ⟨n, ?_, wide_ok run⟩
            unfold bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index at hrow
            split at hrow
            next line there =>
              split at hrow
              · rw [← ok_inj hrow, Slice.from_val] at cell
                rw [there]; exact cell
              · simp at hrow
            · simp at hrow
        have right : ∀ w1 : Values, look (up w1) r = d.or (some old) → Function objects r → ∀ old, look (up v) r = some old →
            ∃ d, Moves p new stubs objects ids r old d ∧ look (up w1) r = d.or (some old) := by
          intro w1 is_ _ old' h
          rw [← look_] at h
          cases h
          exact ⟨d, moves, is_⟩
        have never : ¬ Function objects r ∨ look (up v) r = none → False := by
          rintro (h | h)
          · exact h ⟨ob, s, sym, kind⟩
          · rw [← look_] at h; cases h
        cases d with
        | none => exact Gives.ret (finish w ready (right w (by rw [had, ← look_]; rfl)) (fun h => (never h).elim) fun _ _ => rfl)
        | some x =>
          refine Gives.step fun a put => Gives.ret ?_
          obtain ⟨ready1, this_, others⟩ := insert_ok ready r x _ put
          exact finish a.2 ready1 (right a.2 (by rw [this_]; rfl)) (fun h => (never h).elim) others

#print axioms moved_ok
#print axioms moves_ok
end WasmFunctionMoves
