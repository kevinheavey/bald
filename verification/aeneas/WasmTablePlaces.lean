import WasmTables
import PartialLoop
import WasmCut

/-! Tables that objects define are numbered one after another, each where it first comes. Two symbols have one number if and only if they
name one table. -/
open Aeneas Aeneas.Std Result bald_wasm_tables PartialLoop
namespace WasmTablePlaces
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Ref := Std.Usize × Std.Usize
/-- An object and a table of it, counted with its imports. -/
abbrev Key := Std.Usize × Std.U32
abbrev Objects := Slice (bald_wasm_object.object.Object (σ := σ))

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- The table that symbol `r` defines, if it does. -/
def defines (objects : Objects (σ := σ)) (r : Ref) (k : Key) : Prop :=
  ∃ o s, objects.val[r.1.val]? = some o ∧ o.symbols.val[r.2.val]? = some s ∧ s.kind = 5#u8 ∧ bald_wasm_object.object.Symbol.undefined s = ok false ∧
    k = (r.1, s.index)

theorem defines_one {objects : Objects (σ := σ)} {r : Ref} {k l : Key} (h : defines objects r k) (g : defines objects r l) : k = l := by
  obtain ⟨o, s, a, b, _, _, rfl⟩ := h
  obtain ⟨o', s', a', b', _, _, rfl⟩ := g
  cases a.symm.trans a'
  cases b.symm.trans b'
  rfl

/-- What a list of insertions has for a key, latest first. -/
def held {K V : Type} [DecidableEq K] (l : List (K × V)) (k : K) : Option V := (l.find? (·.1 = k)).map Prod.snd

theorem held_cons {K V : Type} [DecidableEq K] (k q : K) (x : V) (l : List (K × V)) : held ((k, x) :: l) q = if k = q then some x else held l q := by
  unfold held
  by_cases e : k = q <;> simp [e]

theorem held_mem {K V : Type} [DecidableEq K] {l : List (K × V)} {k : K} {x : V} (h : held l k = some x) : (k, x) ∈ l := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have e := List.find?_some hp
  simp only [decide_eq_true_eq] at e
  exact e ▸ List.mem_of_find?_eq_some hp

theorem held_none {K V : Type} [DecidableEq K] {l : List (K × V)} {k : K} (h : held l k = none) : ∀ x, (k, x) ∉ l := by
  intro x mem
  have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp h) _ mem
  simp at this

theorem lookup {K V : Type} [DecidableEq K] {eq : K → K → Result Bool} (exact_ : ∀ a b, eq a b = ok (decide (a = b))) (l : List (K × V)) (k : K) :
    (l.foldr (fun (q, x) rest => do let same ← eq k q; if same then ok (some x) else rest) (ok none) : Result (Option V)) = ok (held l k) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨q, x⟩ := p
    rw [List.foldr_cons, ih, held_cons]
    simp only [exact_, bind_tc_ok]
    by_cases e : k = q
    · subst e; simp
    · simp [e, Ne.symm e]

theorem key_eq (a b : Key) : (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqU32).partialEqInst.eq a b = ok (decide (a = b)) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  by_cases e : a1 = b1 <;> by_cases f : a2 = b2 <;> simp [core.tuple.PartialEqPair.eq, e, f]

theorem ref_eq (a b : Ref) : (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize).partialEqInst.eq a b = ok (decide (a = b)) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  by_cases e : a1 = b1 <;> by_cases f : a2 = b2 <;> simp [core.tuple.PartialEqPair.eq, e, f]

/-- What is known after the first `n` symbols. `places` has the place of each table among all definitions, of which `old` came before. -/
structure Placed (objects : Objects (σ := σ)) (refs : List Ref) (base old n total : Nat) (values : List (Ref × Std.U32)) (places : List (Key × Std.U32)) : Prop where
  few : old ≤ total ∧ total ≤ old+n
  within : ∀ k i, (k, i) ∈ places → old ≤ i.val ∧ i.val < total
  apart : ∀ k l i, (k, i) ∈ places → (l, i) ∈ places → k = l
  one : ∀ k i j, (k, i) ∈ places → (k, j) ∈ places → i = j
  value : ∀ (j : Nat) r k, j < n → refs[j]? = some r → defines objects r k → ∃ i v, (k, i) ∈ places ∧ held values r = some v ∧ v.val = base+i.val

theorem plus {x y z : Std.U32} (room : x.val+y.val < 2^32) (h : x + y = ok z ∨ lift (Std.U32.wrapping_add x y) = ok z) : z.val = x.val+y.val := by
  obtain ⟨v, add, eq⟩ := Wasm.Cut.returned (Std.U32.add_spec (x := x) (y := y) (by scalar_tac))
  rcases h with h | h
  · rw [← ok_inj (add.symm.trans h)]; exact eq
  · rw [← ok_inj h, ← eq]
    have spec := UScalar.add_equiv x y
    rw [add] at spec
    exact congrArg UScalar.val ((UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm)

/-- **Each defined table has one number of its own,** after those of the imports and of the definitions that were there before. -/
theorem define_ok (objects : Objects (σ := σ)) (type_maps : Slice (alloc.vec.Vec Std.U32)) (refs : Slice Ref) (base : Std.U32)
    (definitions : alloc.vec.Vec bald_wasm_types.table_type.TableType) (values : List (Ref × Std.U32))
    (room : base.val+definitions.val.length+refs.val.length < 2^32) :
    Gives (tables.define objects type_maps refs base definitions values) fun r => r.1 = .Ok () →
      (∃ new, r.2.1.val = definitions.val ++ new) ∧ (∀ q, (∀ k, ¬ defines objects q k) → held r.2.2 q = held values q) ∧
      ∃ places, Placed objects refs.val base.val definitions.val.length refs.val.length r.2.1.val.length r.2.2 places := by
  unfold tables.define
  refine Gives.step fun ps none_ => Gives.step fun it iter => ?_
  cases ok_inj none_
  cases ok_inj iter
  unfold tables.define_loop
  refine Gives.loops (inv := fun x => x.1.slice = refs ∧ x.1.i ≤ refs.val.length ∧ (∃ new, x.2.1.val = definitions.val ++ new) ∧
    (∀ q, (∀ k, ¬ defines objects q k) → held x.2.2.1 q = held values q) ∧
    Placed objects refs.val base.val definitions.val.length x.1.i x.2.1.val.length x.2.2.1 x.2.2.2) ?_
    ⟨rfl, Nat.zero_le _, ⟨[], by simp⟩, fun _ _ => rfl, ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, by simp, by simp, by simp, by simp⟩⟩
  rintro ⟨it, defs, vals, places⟩ ⟨slice, le, ⟨new, whole⟩, kept, p⟩
  simp only at slice le whole kept p
  unfold tables.define_loop.body
  refine Gives.step fun ⟨o, it1⟩ next => ?_
  obtain ⟨slice', ends, more⟩ := next_element _ next
  cases o with
  | none =>
    have := (ends rfl).1
    rw [slice] at this
    have e : it.i = refs.val.length := by omega
    exact Gives.ret fun _ => ⟨⟨new, whole⟩, kept, places, e ▸ p⟩
  | some r =>
    obtain ⟨here, moved⟩ := more _ rfl
    rw [slice] at here
    simp only at slice' moved
    have lt := (List.getElem?_eq_some_iff.mp here).1
    -- A symbol that defines no table changes nothing.
    have skip : (∀ k, ¬ defines objects r k) → Placed objects refs.val base.val definitions.val.length it1.i defs.val.length vals places := by
      intro not_
      rw [moved]
      refine ⟨⟨p.few.1, by have := p.few.2; omega⟩, p.within, p.apart, p.one, fun j q k small at_ d => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with l | l
      · exact p.value j q k l at_ d
      · subst l
        cases at_.symm.trans here
        exact absurd d (not_ k)
    refine Gives.step fun ob o1 => Gives.step fun s sym => ?_
    have o1 : objects.val[r.1.val]? = some ob := by
      unfold Slice.index_usize at o1
      split at o1
      · simp at o1
      next z h => rw [← ok_inj o1]; simpa using h
    have sym := got _ sym
    have just : ∀ k, defines objects r k → s.kind = 5#u8 ∧ bald_wasm_object.object.Symbol.undefined s = ok false ∧ k = (r.1, s.index) := by
      rintro k ⟨o', s', a, b, c, d, e⟩
      cases a.symm.trans o1
      cases b.symm.trans sym
      exact ⟨c, d, e⟩
    split
    next kind =>
      refine Gives.step fun u und => ?_
      cases u with
      | true => exact Gives.ret ⟨slice'.trans slice, by rw [moved]; exact lt, ⟨new, whole⟩, kept, skip fun k d => by cases ok_inj ((just k d).2.1.symm.trans und)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Gives.step fun _ _ => Gives.step fun b _ => ?_
        cases b with
        | true =>
          simp only [↓reduceIte]
          exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret (by nofun)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Gives.step fun t _ => ?_
          cases t with
          | Err e =>
            refine Gives.step fun cf branch => ?_
            cases ok_inj branch
            exact Gives.step fun r2 bad => Gives.ret fun eq => by
              simp only at eq
              subst eq
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at bad
          | Ok ty =>
            refine Gives.step fun cf branch => ?_
            cases ok_inj branch
            refine Gives.step fun ⟨place, places1, defs1⟩ interned => Gives.step fun v sum => Gives.step fun ⟨old, values1⟩ put => Gives.ret ?_
            have mine : defines objects r (r.1, s.index) := ⟨ob, s, o1, sym, kind, und, rfl⟩
            have put : values1 = (r, v) :: vals := by
              unfold hashbrown_1.map.HashMap.insert at put
              obtain ⟨_, _, put⟩ := bound put
              cases ok_inj put; rfl
            -- The table is known, or it is new and comes last.
            have found : ((r.1, s.index), place) ∈ places1 ∧ (∃ new, defs1.val = definitions.val ++ new) ∧
                (∀ e ∈ places, e ∈ places1) ∧ (places1 = places ∧ defs1 = defs ∨
                  places1 = ((r.1, s.index), place) :: places ∧ defs1.val.length = defs.val.length+1 ∧ place.val = defs.val.length ∧
                    ∀ i, ((r.1, s.index), i) ∉ places) := by
              unfold bald_wasm_values.numbers.intern at interned
              rw [lookup key_eq] at interned
              obtain ⟨known, e, interned⟩ := bound interned
              have e := ok_inj e
              cases known with
              | some q =>
                cases ok_inj interned
                exact ⟨held_mem e, ⟨new, whole⟩, fun _ h => h, .inl ⟨rfl, rfl⟩⟩
              | none =>
                obtain ⟨q, cast, interned⟩ := bound interned
                obtain ⟨x, _, interned⟩ := bound interned
                obtain ⟨d, push, interned⟩ := bound interned
                cases ok_inj interned
                have push := pushed _ push
                have few := p.few
                refine ⟨by simp, ⟨new ++ [x], by rw [push, whole]; simp⟩, fun _ h => List.mem_cons_of_mem _ h, .inr ⟨rfl, by simp [push], ?_, held_none e⟩⟩
                rw [← ok_inj cast, UScalar.cast_val_eq]
                have len : (alloc.vec.Vec.len defs).val = defs.val.length := by simp
                rw [len]
                exact Nat.mod_eq_of_lt (by show _ < 2^32; omega)
            obtain ⟨mem, whole1, keep, cases_⟩ := found
            have few := p.few
            have small : place.val < defs1.val.length ∧ defs1.val.length ≤ defs.val.length+1 := by
              rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, len, is, _⟩
              · exact ⟨(p.within _ _ mem).2, by omega⟩
              · omega
            have v_is := plus (x := base) (y := place) (by omega) (by first | exact .inl sum | exact .inr sum)
            refine ⟨slice'.trans slice, by rw [moved]; exact lt, whole1, fun q none_ => ?_, ?_⟩
            · simp only [put]
              rw [held_cons, ite_eq_right fun e => none_ _ (e ▸ mine)]
              exact kept q none_
            simp only [moved]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, len, is, _⟩ <;> omega
            · intro k i h
              rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, len, is, _⟩
              · exact p.within k i h
              · rcases List.mem_cons.mp h with h | h
                · cases h; omega
                · have := p.within k i h; omega
            · intro k l i hk hl
              rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, len, is, _⟩
              · exact p.apart k l i hk hl
              · rcases List.mem_cons.mp hk with hk | hk <;> rcases List.mem_cons.mp hl with hl | hl
                · cases hk; cases hl; rfl
                · cases hk; have := p.within l _ hl; omega
                · cases hl; have := p.within k _ hk; omega
                · exact p.apart k l i hk hl
            · intro k i j hi hj
              rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, len, is, fresh⟩
              · exact p.one k i j hi hj
              · rcases List.mem_cons.mp hi with hi | hi <;> rcases List.mem_cons.mp hj with hj | hj
                · cases hi; cases hj; rfl
                · cases hi; exact absurd hj (fresh _)
                · cases hj; exact absurd hi (fresh _)
                · exact p.one k i j hi hj
            · intro j q k lt' at_ d
              rw [put, held_cons]
              by_cases e : r = q
              · subst e
                rw [ite_eq_left rfl]
                exact ⟨place, v, defines_one mine d ▸ mem, rfl, v_is⟩
              · rw [ite_eq_right e]
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt') with l | l
                · obtain ⟨i, w, a, b, c⟩ := p.value j q k l at_ d
                  exact ⟨i, w, keep _ a, b, c⟩
                · subst l
                  exact absurd (Option.some.inj (here.symm.trans at_)) e
    next kind => exact Gives.ret ⟨slice'.trans slice, by rw [moved]; exact lt, ⟨new, whole⟩, kept, skip fun k d => kind (just k d).1⟩

/-- So two defined tables have one number only if they are one table. -/
theorem Placed.distinct {objects : Objects (σ := σ)} {refs : List Ref} {base old n total : Nat} {values places} (h : Placed objects refs base old n total values places)
    {i j : Nat} {r q : Ref} {k l : Key} {v : Std.U32} (hi : i < n) (hj : j < n) (ri : refs[i]? = some r) (rj : refs[j]? = some q)
    (dr : defines objects r k) (dq : defines objects q l) (vr : held values r = some v) (vq : held values q = some v) : k = l := by
  obtain ⟨a, x, ha, hx, ea⟩ := h.value i r k hi ri dr
  obtain ⟨b, y, hb, hy, eb⟩ := h.value j q l hj rj dq
  cases hx.symm.trans vr
  cases hy.symm.trans vq
  have : a = b := UScalar.eq_of_val_eq (by omega)
  subst this
  exact h.apart k l a ha hb

#print axioms define_ok
#print axioms Placed.distinct
end WasmTablePlaces
