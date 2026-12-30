import WasmMemoryValues
import WasmSymbolMap
import WasmCut

/-! Symbols get the numbers of what they define: a function, a global or a tag its own, and data the address of its segment or of the pool with
that string. The table with them is a map (`WasmSymbolMap`), of which this translation has its own copy. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_values PartialLoop
open WasmSymbolMap (at_ Ready look ok_inj Key)
namespace WasmSymbolNumbers
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Values := bald_wasm_memory_values.bald_wasm_values.values.SymbolValues
abbrev Objects := Slice (bald_wasm_memory_values.bald_wasm_object.object.Object (σ := σ))

/-- The table, in the other translation. -/
def up (v : Values) : _root_.bald_wasm_values.values.SymbolValues := ⟨v.entries, v.maximum⟩

theorem step_of {α β : Type} {m : Result α} {f : α → Result β} {a : α} {r : Result β} (h : m = ok a) (g : f a = r) : (do let x ← m; f x) = r := by
  subst h; simpa using g

/-- Both translations of `insert` do the same. -/
theorem insert_up (v : Values) (k : Key) (x : Std.U64) {r} (h : bald_wasm_memory_values.bald_wasm_values.values.SymbolValues.insert v k x = ok r) :
    _root_.bald_wasm_values.values.SymbolValues.insert (up v) k x = ok (r.1, up r.2) := by
  obtain ⟨o, i⟩ := k
  unfold bald_wasm_memory_values.bald_wasm_values.values.SymbolValues.insert at h
  obtain ⟨⟨s, back⟩, h1, h⟩ := bound h
  obtain ⟨⟨old, set⟩, h2, h⟩ := bound h
  obtain ⟨⟨marks, present⟩, h3, h⟩ := bound h
  obtain ⟨⟨rows, last⟩, h4, h⟩ := bound h
  obtain ⟨answer, h5, h⟩ := bound h
  cases ok_inj h
  unfold _root_.bald_wasm_values.values.SymbolValues.insert
  exact step_of h1 (step_of h2 (step_of h3 (step_of h4 (step_of h5 rfl))))

/-- **`insert` changes the number of one symbol.** -/
theorem insert_ok {v : Values} (ready : Ready (up v)) (k : Key) (x : Std.U64) :
    Gives (bald_wasm_memory_values.bald_wasm_values.values.SymbolValues.insert v k x) fun r =>
      Ready (up r.2) ∧ look (up r.2) k = some x ∧ ∀ q, q ≠ k → look (up r.2) q = look (up v) q :=
  fun _ run => WasmSymbolMap.insert_ok ready k x _ (insert_up v k x run)

theorem index_ok {T : Type} {t : List (List T)} {n : Std.Usize} {s : Slice T}
    (h : bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index t n = ok s) : t[n.val]? = some s.val := by
  unfold bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index at h
  split at h
  next r there =>
    split at h
    · rw [← ok_inj h, there, Slice.from_val]
    · simp at h
  · simp at h

theorem slice_ok {T : Type} {s : Slice T} {i : Std.Usize} {x : T} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  next z here => rw [← ok_inj h]; simpa using here

theorem expect_ok {T : Type} {o : Option T} {m : Str} {x : T} (h : core.option.Option.expect o m = ok x) : o = some x := by
  cases o <;> simp [core.option.Option.expect] at h
  exact congrArg some h

theorem minus {a b c : Std.Usize} (le : b.val ≤ a.val) (h : a - b = ok c ∨ lift (Std.Usize.wrapping_sub a b) = ok c) : c.val = a.val-b.val := by
  obtain ⟨v, sub, eq⟩ := Wasm.Cut.returned (Std.Usize.sub_spec (x := a) (y := b) le)
  have eq : v.val = a.val-b.val := by have := eq.1; omega
  rcases h with h | h
  · rw [← ok_inj (sub.symm.trans h)]; exact eq
  · have spec := UScalar.sub_equiv a b
    rw [sub] at spec
    have : v = c := ((UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm).symm.trans (ok_inj h)
    rw [← this]; exact eq

/-- The symbol, and the object that it is in. -/
def Symbol (objects : Objects (σ := σ)) (r : Key) (o : bald_wasm_memory_values.bald_wasm_object.object.Object (σ := σ)) (s : bald_wasm_memory_values.bald_wasm_object.object.Symbol) : Prop :=
  objects.val[r.1.val]? = some o ∧ o.symbols.val[r.2.val]? = some s

theorem Symbol.one {objects : Objects (σ := σ)} {r : Key} {o o' s s'} (h : Symbol objects r o s) (g : Symbol objects r o' s') : o = o' ∧ s = s' := by
  cases h.1.symm.trans g.1
  exact ⟨rfl, Option.some.inj (h.2.symm.trans g.2)⟩

/-- **The number of a function that a symbol defines is that of the function,** and the address of data is its segment's with the offset added, or where
the merged string is. -/
theorem defined_ok (o : bald_wasm_memory_values.bald_wasm_object.object.Object (σ := σ)) (s : bald_wasm_memory_values.bald_wasm_object.object.Symbol) (oi : Std.Usize)
    (ids : List (List (Option Std.U32))) (addrs : List (List (Option Std.U64))) (strings : bald_wasm_memory_values.bald_wasm_strings.strings.Strings (σ := σ)) :
    Gives (defined o s oi ids addrs strings) fun res => ∀ v, res = .Ok v →
      (s.kind = 0#u8 → o.imports.val.length ≤ s.index.val → ∃ n x, (ids[oi.val]?).bind (·[s.index.val-o.imports.val.length]?) = some (some n) ∧
        v = some x ∧ x.val = n.val) ∧
      (s.kind = 1#u8 → ∃ base x, (addrs[oi.val]?).bind (·[s.index.val]?) = some (some base) ∧ v = some x ∧
        ∃ merged pooled, o.data_strings.val[s.index.val]? = some merged ∧
          (if merged then bald_wasm_memory_values.bald_wasm_strings.strings.Strings.symbol_address strings oi s = ok pooled else pooled = none) ∧
          match pooled with | some a => x = a | none => x.val = base.val+s.offset.val) := by
  unfold defined
  refine Gives.step fun index cast => ?_
  have index_ : index.val = s.index.val := by rw [← ok_inj cast]; simp
  split
  next kind =>
    refine Gives.step fun row hrow => Gives.step fun i3 sub => Gives.step fun o1 cell => Gives.step fun n some_ => Gives.step fun x wide => Gives.ret ?_
    rintro v ⟨⟩
    refine ⟨fun _ le => ?_, fun k => absurd (kind.symm.trans k) (by decide)⟩
    have len : (alloc.vec.Vec.len o.imports).val = o.imports.val.length := by simp
    have i3_ := minus (a := index) (b := alloc.vec.Vec.len o.imports) (by rw [len, index_]; exact le) (by first | exact .inl sub | exact .inr sub)
    rw [len, index_] at i3_
    have cell := slice_ok cell
    rw [i3_] at cell
    have some_ := expect_ok some_
    subst some_
    refine ⟨n, x, ?_, rfl, by rw [← ok_inj wide]; simp⟩
    rw [index_ok hrow]; exact cell
  next kind =>
    refine Gives.step fun merged hm => Gives.step fun pool hp => Gives.step fun row hrow => Gives.step fun base cell => Gives.step fun res placed =>
      Gives.step fun cf branch => ?_
    have hm := got _ hm
    rw [index_] at hm
    have cell := slice_ok cell
    rw [index_] at cell
    cases res with
    | Err e =>
      cases ok_inj branch
      exact fun res back v eq => by subst eq; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at back
    | Ok x =>
      cases ok_inj branch
      refine Gives.ret ?_
      rintro v ⟨⟩
      refine ⟨fun k => absurd (kind.symm.trans k) (by decide), fun _ => ?_⟩
      unfold data_address at placed
      obtain ⟨pooled, look_, placed⟩ := bound placed
      unfold placed_address at placed
      obtain ⟨r1, c1, placed⟩ := bound placed
      cases base with
      | none =>
        have c1 := (by simpa [core.option.Option.Insts.AnyhowContextTNever.context] using c1 : core.result.Result.Err _ = r1)
        subst c1
        simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at placed
      | some b =>
        have c1 := (by simpa [core.option.Option.Insts.AnyhowContextTNever.context] using c1 : core.result.Result.Ok b = r1)
        subst c1
        obtain ⟨cf, h, placed⟩ := bound placed
        cases ok_inj h
        obtain ⟨sum, plus, placed⟩ := bound placed
        obtain ⟨r2, c2, placed⟩ := bound placed
        cases sum with
        | none =>
          have c2 := (by simpa [core.option.Option.Insts.AnyhowContextTNever.context] using c2 : core.result.Result.Err _ = r2)
          subst c2
          simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at placed
        | some t =>
          have c2 := (by simpa [core.option.Option.Insts.AnyhowContextTNever.context] using c2 : core.result.Result.Ok t = r2)
          subst c2
          obtain ⟨cf, h, placed⟩ := bound placed
          cases ok_inj h
          obtain ⟨y, un, placed⟩ := bound placed
          have placed := (by simpa using placed : y = x)
          subst placed
          have un := ok_inj un
          have t_ : t.val = b.val+s.offset.val := by
            have := U64.checked_add_bv_spec b s.offset
            rw [ok_inj plus] at this
            exact this.2.1
          refine ⟨b, y, by rw [index_ok hrow]; exact cell, rfl, merged, pooled, hm, ?_, ?_⟩
          · cases merged with
            | false =>
              have hp := (by simpa [core.bool.Bool.then_some] using hp : none = pool)
              subst hp
              exact (ok_inj look_).symm
            | true =>
              have hp := (by simpa [core.bool.Bool.then_some] using hp : some strings = pool)
              subst hp
              exact look_
          · cases pooled with
            | some a => simpa [core.option.Option.unwrap_or] using un.symm
            | none =>
              have : t = y := by simpa [core.option.Option.unwrap_or] using un
              rw [← this]; exact t_
  next other0 other1 =>
    refine Gives.ret ?_
    rintro v ⟨⟩
    exact ⟨fun k => absurd (k.trans rfl) other0, fun k => absurd (k.trans rfl) other1⟩

section
variable {T : Type} (inst : core.ops.function.Fn T (Key × bald_wasm_memory_values.bald_wasm_object.object.Symbol) (Option (Option Std.U64))) (objects : Objects (σ := σ)) (ids : List (List (Option Std.U32)))
  (addrs : List (List (Option Std.U64))) (strings : bald_wasm_memory_values.bald_wasm_strings.strings.Strings (σ := σ)) (other : T)

/-- What symbol `r` gets, if anything: what `other` says, or the number of what it defines. -/
def Gets (r : Key) (d : Option Std.U64) : Prop :=
  ∃ o s, Symbol objects r o s ∧ (inst.call other (r, s) = ok (some d) ∨ inst.call other (r, s) = ok none ∧ defined o s r.1 ids addrs strings = ok (.Ok d))

theorem Gets.one {r : Key} {d e : Option Std.U64} (h : Gets inst objects ids addrs strings other r d) (g : Gets inst objects ids addrs strings other r e) : d = e := by
  obtain ⟨o, s, sym, h⟩ := h
  obtain ⟨o', s', sym', g⟩ := g
  obtain ⟨rfl, rfl⟩ := sym.one sym'
  rcases h with h | ⟨h, h'⟩ <;> rcases g with g | ⟨g, g'⟩
  · exact Option.some.inj (ok_inj (h.symm.trans g))
  · cases ok_inj (h.symm.trans g)
  · cases ok_inj (h.symm.trans g)
  · cases ok_inj (h'.symm.trans g'); rfl

/-- **Each symbol in the list gets its number.** One without a number keeps what it had, as do symbols that aren't in the list. -/
theorem symbols_ok (symbols : Slice Key) {v : Values} (ready : Ready (up v)) :
    Gives (number_symbols inst objects symbols ids addrs strings other v) fun w => w.1 = .Ok () → Ready (up w.2) ∧
      (∀ r ∈ symbols.val, ∃ d, Gets inst objects ids addrs strings other r d ∧ look (up w.2) r = d.or (look (up v) r)) ∧
      ∀ r ∉ symbols.val, look (up w.2) r = look (up v) r := by
  unfold number_symbols
  refine Gives.step fun it iter => ?_
  cases ok_inj iter
  unfold number_symbols_loop
  refine Gives.loops (inv := fun x => x.1.slice = symbols ∧ Ready (up x.2) ∧
      (∀ (j : Nat) r, j < x.1.i → symbols.val[j]? = some r → ∃ d, Gets inst objects ids addrs strings other r d ∧ look (up x.2) r = d.or (look (up v) r)) ∧
      ∀ r, (∀ j < x.1.i, symbols.val[j]? ≠ some r) → look (up x.2) r = look (up v) r) ?_
    ⟨rfl, ready, by simp, fun _ _ => rfl⟩
  rintro ⟨it, w⟩ ⟨slice, ready, done, kept⟩
  simp only at slice ready done kept
  unfold number_symbols_loop.body
  refine Gives.step fun ⟨o, it1⟩ next => ?_
  obtain ⟨slice', ends, more⟩ := next_element _ next
  cases o with
  | none =>
    have over := (ends rfl).1
    rw [slice] at over
    refine Gives.ret fun _ => ⟨ready, fun r mem => ?_, fun r out => kept r fun j _ at' => out (List.mem_of_getElem? at')⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
    exact done j r (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 over) hj
  | some r =>
    obtain ⟨here, moved⟩ := more _ rfl
    rw [slice] at here
    simp only at slice' moved
    -- What this symbol had before, if it came before.
    have before : ∀ d, Gets inst objects ids addrs strings other r d → look (up w) r = d.or (look (up v) r) ∨ look (up w) r = look (up v) r := by
      intro d gets
      by_cases seen : ∃ j < it.i, symbols.val[j]? = some r
      · obtain ⟨j, lt, at'⟩ := seen
        obtain ⟨e, gets', is_⟩ := done j r lt at'
        cases Gets.one _ _ _ _ _ _ gets gets'
        exact .inl is_
      · exact .inr (kept r fun j lt at' => seen ⟨j, lt, at'⟩)
    have finish : ∀ (w1 : Values) d, Gets inst objects ids addrs strings other r d → Ready (up w1) → look (up w1) r = d.or (look (up v) r) →
        (∀ q, q ≠ r → look (up w1) q = look (up w) q) → it1.slice = symbols ∧ Ready (up w1) ∧
        (∀ (j : Nat) r, j < it1.i → symbols.val[j]? = some r → ∃ d, Gets inst objects ids addrs strings other r d ∧ look (up w1) r = d.or (look (up v) r)) ∧
        ∀ r, (∀ j < it1.i, symbols.val[j]? ≠ some r) → look (up w1) r = look (up v) r := by
      intro w1 d gets ready1 this_ others
      refine ⟨slice'.trans slice, ready1, fun j q lt at' => ?_, fun q out => ?_⟩
      · by_cases e : q = r
        · subst e; exact ⟨d, gets, this_⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (moved ▸ lt)) with l | l
          · obtain ⟨d', a, b⟩ := done j q l at'
            exact ⟨d', a, by rw [others q e]; exact b⟩
          · subst l; exact absurd (Option.some.inj (at'.symm.trans here)) e
      · have e : q ≠ r := fun e => out it.i (by omega) (e ▸ here)
        rw [others q e]; exact kept q fun j lt => out j (by omega)
    have nothing : ∀ gets : Gets inst objects ids addrs strings other r none, look (up w) r = (none : Option Std.U64).or (look (up v) r) := by
      intro gets
      rcases before none gets with h | h <;> simpa using h
    have stored : ∀ (x : Std.U64) {a : Option Std.U64 × Values}, Gets inst objects ids addrs strings other r (some x) →
        bald_wasm_memory_values.bald_wasm_values.values.SymbolValues.insert w r x = ok a → _ := fun x a gets put =>
      have ⟨ready1, this_, others⟩ := insert_ok ready r x _ put
      finish a.2 (some x) gets ready1 (by rw [this_]; rfl) others
    refine Gives.step fun ob ho => Gives.step fun s hs => Gives.step fun g call => ?_
    have sym : Symbol objects r ob s := ⟨slice_ok ho, got _ hs⟩
    cases g with
    | none =>
      refine Gives.step fun res run => Gives.step fun cf branch => ?_
      cases res with
      | Err e =>
        cases ok_inj branch
        exact Gives.step fun r2 bad => Gives.ret fun eq => by
          simp only at eq
          subst eq
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at bad
      | Ok d =>
        cases ok_inj branch
        cases d with
        | none => exact Gives.ret (finish w none ⟨ob, s, sym, .inr ⟨call, run⟩⟩ ready (nothing ⟨ob, s, sym, .inr ⟨call, run⟩⟩) fun _ _ => rfl)
        | some x => exact Gives.step fun a put => Gives.ret (stored x ⟨ob, s, sym, .inr ⟨call, run⟩⟩ put)
    | some d =>
      cases d with
      | none => exact Gives.ret (finish w none ⟨ob, s, sym, .inl call⟩ ready (nothing ⟨ob, s, sym, .inl call⟩) fun _ _ => rfl)
      | some x => exact Gives.step fun a put => Gives.ret (stored x ⟨ob, s, sym, .inl call⟩ put)
end

/-- Symbol `r` defines item `i` of its object, a global (`kind` 2) or a tag (4), counted without imports. -/
def Item (objects : Objects (σ := σ)) (kind : Std.U8) (r : Key) (i : Nat) : Prop :=
  ∃ o s, Symbol objects r o s ∧ s.kind = kind ∧ bald_wasm_memory_values.bald_wasm_object.object.Symbol.undefined s = ok false ∧
    s.index.val = (if kind = 2#u8 then o.globals.val.length else o.tag_imports.val.length)+i

theorem Item.one {objects : Objects (σ := σ)} {kind r i j} (h : Item objects kind r i) (g : Item objects kind r j) : i = j := by
  obtain ⟨o, s, a, _, _, b⟩ := h
  obtain ⟨o', s', a', _, _, b'⟩ := g
  obtain ⟨rfl, rfl⟩ := a.one a'
  omega

/-- What the table of numbers has for an item. -/
theorem item_ok {ids : bald_wasm_memory_values.bald_wasm_values.values.IndexedValues Std.U32} {k : Key} {n : Std.U32}
    (h : bald_wasm_memory_values.bald_wasm_values.values.IndexedValues.Insts.CoreOpsIndexIndexShared0PairUsizeUsizeT.index ids k = ok n) :
    at_ (T := Option Std.U32) ids.entries k = some (some n) := by
  obtain ⟨o, i⟩ := k
  unfold bald_wasm_memory_values.bald_wasm_values.values.IndexedValues.Insts.CoreOpsIndexIndexShared0PairUsizeUsizeT.index at h
  obtain ⟨found, look_, h⟩ := bound h
  have h := expect_ok h
  subst h
  unfold at_
  cases e : (ids.entries : List (List (Option Std.U32)))[o.val]? with
  | none => simp [bald_wasm_memory_values.bald_wasm_values.values.IndexedValues.get, bald_ragged_table.RaggedTable.get, e, core.option.Try.branch,
      core.option.FromResidual.from_residual] at look_
  | some row =>
    by_cases small : row.length ≤ Std.Usize.max
    · cases f : row[i.val]? with
      | none => simp [bald_wasm_memory_values.bald_wasm_values.values.IndexedValues.get, bald_ragged_table.RaggedTable.get, e, f, small, core.option.Try.branch,
          core.option.FromResidual.from_residual, core.slice.Slice.get, core.slice.index.Usize.get] at look_
      | some x =>
        cases x <;> simp [bald_wasm_memory_values.bald_wasm_values.values.IndexedValues.get, bald_ragged_table.RaggedTable.get, e, f, small,
          core.option.Try.branch, core.slice.Slice.get, core.slice.index.Usize.get, core.option.Option.as_ref] at look_
        simpa [f] using look_
    · simp [bald_wasm_memory_values.bald_wasm_values.values.IndexedValues.get, bald_ragged_table.RaggedTable.get, e, small, core.option.Try.branch,
        core.option.FromResidual.from_residual] at look_

/-- **Symbols get the numbers of the globals or tags that they define,** and others keep theirs. A symbol's index is not that of an import. -/
theorem items_ok (objects : Objects (σ := σ)) (symbols : Slice Key) (kind : Std.U8) (ids : bald_wasm_memory_values.bald_wasm_values.values.IndexedValues Std.U32)
    {v : Values} (ready : Ready (up v))
    (own : ∀ r ∈ symbols.val, ∀ o s, Symbol objects r o s → s.kind = kind → bald_wasm_memory_values.bald_wasm_object.object.Symbol.undefined s = ok false → ∃ i, Item objects kind r i) :
    Gives (number_items objects symbols kind ids v) fun w => Ready (up w) ∧
      (∀ r ∈ symbols.val, ∀ i, Item objects kind r i → ∃ n x, (ids.entries[r.1.val]?).bind (·[i]?) = some (some n) ∧ look (up w) r = some x ∧ x.val = n.val) ∧
      ∀ r, (r ∉ symbols.val ∨ ∀ i, ¬ Item objects kind r i) → look (up w) r = look (up v) r := by
  unfold number_items
  refine Gives.step fun it iter => ?_
  cases ok_inj iter
  unfold number_items_loop
  refine Gives.loops (inv := fun x => x.1.slice = symbols ∧ Ready (up x.2) ∧
      (∀ (j : Nat) r i, j < x.1.i → symbols.val[j]? = some r → Item objects kind r i → ∃ n y, (ids.entries[r.1.val]?).bind (·[i]?) = some (some n) ∧
        look (up x.2) r = some y ∧ y.val = n.val) ∧
      ∀ r, (r ∉ symbols.val ∨ ∀ i, ¬ Item objects kind r i) → look (up x.2) r = look (up v) r) ?_
    ⟨rfl, ready, by simp, fun _ _ => rfl⟩
  rintro ⟨it, w⟩ ⟨slice, ready, done, kept⟩
  simp only at slice ready done kept
  unfold number_items_loop.body
  refine Gives.step fun ⟨o, it1⟩ next => ?_
  obtain ⟨slice', ends, more⟩ := next_element _ next
  cases o with
  | none =>
    have over := (ends rfl).1
    rw [slice] at over
    refine Gives.ret ⟨ready, fun r mem i item => ?_, kept⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
    exact done j r i (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 over) hj item
  | some r =>
    obtain ⟨here, moved⟩ := more _ rfl
    rw [slice] at here
    simp only at slice' moved
    have mem := List.mem_of_getElem? here
    -- A symbol that defines no such item changes nothing.
    have skip : (∀ i, ¬ Item objects kind r i) → ∀ (j : Nat) q i, j < it1.i → symbols.val[j]? = some q → Item objects kind q i →
        ∃ n y, (ids.entries[q.1.val]?).bind (·[i]?) = some (some n) ∧ look (up w) q = some y ∧ y.val = n.val := by
      intro not_ j q i lt at' item
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (moved ▸ lt)) with l | l
      · exact done j q i l at' item
      · subst l
        cases at'.symm.trans here
        exact absurd item (not_ i)
    refine Gives.step fun ob ho => Gives.step fun s hs => ?_
    have ho := slice_ok ho
    have hs := got _ hs
    have sym : Symbol objects r ob s := ⟨ho, hs⟩
    split
    next is_ =>
      refine Gives.step fun u und => ?_
      cases u with
      | true =>
        refine Gives.ret ⟨slice'.trans slice, ready, skip ?_, kept⟩
        rintro i ⟨o', s', a, _, b, _⟩
        obtain ⟨rfl, rfl⟩ := sym.one a
        cases ok_inj (und.symm.trans b)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Gives.step fun imports count => Gives.step fun i2 cast => Gives.step fun i3 sub => Gives.step fun n number => Gives.step fun x wide =>
          Gives.step fun ⟨old, w1⟩ put => Gives.ret ?_
        obtain ⟨i, item⟩ := own r mem ob s sym is_ und
        obtain ⟨o', s', a, _, _, at'⟩ := id item
        obtain ⟨rfl, rfl⟩ := sym.one a
        have count_ : imports.val = if kind = 2#u8 then ob.globals.val.length else ob.tag_imports.val.length := by
          split at count
          next e => rw [← ok_inj count, ite_eq_left e]; simp
          next e => rw [← ok_inj count, ite_eq_right e]; simp
        have i2_ : i2.val = s.index.val := by rw [← ok_inj cast]; simp
        have i3_ := minus (a := i2) (b := imports) (by omega) (by first | exact .inl sub | exact .inr sub)
        have i3_ : i3.val = i := by omega
        have number := item_ok number
        obtain ⟨ready1, this_, others⟩ := insert_ok ready r x _ put
        refine ⟨slice'.trans slice, ready1, fun j q i' lt at' item' => ?_, fun q out => ?_⟩
        · by_cases e : q = r
          · subst e
            cases item.one item'
            refine ⟨n, x, ?_, this_, by rw [← ok_inj wide]; simp⟩
            rw [← i3_]; exact number
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (moved ▸ lt)) with l | l
            · obtain ⟨n', y, a, b, c⟩ := done j q i' l at' item'
              exact ⟨n', y, a, by rw [others q e]; exact b, c⟩
            · subst l
              exact absurd (Option.some.inj (at'.symm.trans here)) e
        · have e : q ≠ r := by
            rintro rfl
            rcases out with out | out
            · exact out mem
            · exact out i item
          rw [others q e]; exact kept q out
    next other =>
      refine Gives.ret ⟨slice'.trans slice, ready, skip ?_, kept⟩
      rintro i ⟨o', s', a, b, _⟩
      obtain ⟨rfl, rfl⟩ := sym.one a
      exact other b

#print axioms insert_ok
#print axioms defined_ok
#print axioms symbols_ok
#print axioms items_ok
end WasmSymbolNumbers
