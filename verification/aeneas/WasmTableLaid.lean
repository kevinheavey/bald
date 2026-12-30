import WasmTableImports
import WasmRun

/-! All tables of a module together, as `Tables::layout` numbers them: imports, then the tables that objects define, and the table of functions
either among the former or before or after the latter. No other table has the number of the table of functions. -/
open Aeneas Aeneas.Std Result bald_wasm_tables PartialLoop WasmTablePlaces WasmTableImports
open core.iter.traits.iterator
namespace WasmTableLaid
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The name of the table of functions. -/
def functions : Str := toStr "__indirect_function_table"

theorem functions_is : bald_wasm_types.table_type.INDIRECT = functions := by
  rw [bald_wasm_types.table_type.INDIRECT]; rfl

theorem functions_eq (s : Str) : core.str.traits.PartialEqStr.eq s bald_wasm_types.table_type.INDIRECT = ok (decide (s = functions)) := by
  rw [functions_is]
  by_cases e : s = functions <;> simp_all [core.str.traits.PartialEqStr.eq]

/-- Symbol `r` is `s`, a table. -/
def Table (objects : Objects (σ := σ)) (r : Ref) (s : bald_wasm_object.object.Symbol) : Prop :=
  ∃ o, objects.val[r.1.val]? = some o ∧ o.symbols.val[r.2.val]? = some s ∧ s.kind = 5#u8

theorem object_is {objects : Objects (σ := σ)} {i : Std.Usize} {o} (h : Slice.index_usize objects i = ok o) : objects.val[i.val]? = some o := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  next z e => rw [← ok_inj h]; simpa using e

/-- If a filtered iterator could be collected, the test has an answer for all that came. -/
theorem tested {I T F : Type} {it : Iterator I T} {fn : core.ops.function.FnMut F T Bool} {f : F} (keeps : ∀ x b f', fn.call_mut f x = ok (b, f') → f' = f)
    {i : I} {xs : List T} (yields : it.Yields i xs) : ∀ {acc out : List T}, alloc.vec.FromIteratorVec.iterToList (IteratorFilter it fn) ⟨i, f⟩ acc = ok out →
      ∀ x ∈ xs, ∃ b, fn.call_mut f x = ok (b, f) := by
  induction yields with
  | nil => intro _ _ _ x mem; cases mem
  | @cons i j x xs step _ ih =>
    intro acc out run y mem
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    obtain ⟨⟨o, it'⟩, next, rest⟩ := bound run
    have next' := next
    change core.iter.adapters.filter.Filter.next it fn ⟨i, f⟩ = _ at next'
    unfold core.iter.adapters.filter.Filter.next at next'
    rw [WasmRun.unroll] at next'
    obtain ⟨c, first, next'⟩ := bound next'
    simp only [step, bind_ok, bind_tc_ok, uncurry_apply_pair] at first
    obtain ⟨⟨b, p⟩, call, first⟩ := bound first
    cases keeps _ _ _ call
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨b, call⟩
    cases b with
    | true =>
      cases ok_inj first
      cases ok_inj next'
      exact ih rest y mem
    | false =>
      cases ok_inj first
      refine ih (acc := acc) (out := out) ?_ y mem
      rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
      change (core.iter.adapters.filter.Filter.next it fn ⟨j, f⟩ >>= _) = _
      rw [show core.iter.adapters.filter.Filter.next it fn ⟨j, f⟩ = ok (o, it') from next']
      simpa only [bind_ok, bind_tc_ok] using rest

/-- The list of symbols that are tables: what `layout` collects first. -/
theorem symbols_ok (objects : Objects (σ := σ)) (refs : Slice Ref) {v : alloc.vec.Vec Ref}
    (run : Iterator.collect.default (IteratorFilter (IteratorCopied (IteratorSliceIter Ref) (BuiltinCopy Ref))
      tables.Tables.layout.closure.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeBool) (core.iter.traits.collect.FromIteratorVec Ref) ⟨⟨⟨refs, 0⟩⟩, objects⟩ = ok v) :
    v.val.length ≤ refs.val.length ∧ (∀ r ∈ v.val, ∃ s, Table objects r s) ∧ ∀ r ∈ refs.val, ∀ s, Table objects r s → r ∈ v.val := by
  let key (r : Ref) : Bool := (((objects.val[r.1.val]?).bind (·.symbols.val[r.2.val]?)).map fun s => decide (s.kind = 5#u8)).getD false
  have yields := ((Iterator.Yields.ofSlice refs 0).copied (BuiltinCopy Ref))
  have keeps : ∀ x b f', tables.Tables.layout.closure.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeBool.call_mut objects x = ok (b, f') → f' = objects ∧ b = key x ∧
      ∃ s, objects.val[x.1.val]?.bind (·.symbols.val[x.2.val]?) = some s := by
    intro x b f' h
    unfold tables.Tables.layout.closure.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeBool.call_mut at h
    obtain ⟨o, h1, h⟩ := bound h
    obtain ⟨s, h2, h⟩ := bound h
    have h1 := object_is h1
    have h2 := got _ h2
    cases ok_inj h
    exact ⟨rfl, by simp [key, h1, h2], s, by simp [h1, h2]⟩
  have all : ∀ x ∈ refs.val, ∃ b, tables.Tables.layout.closure.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeBool.call_mut objects x = ok (b, objects) := by
    have listed := run
    unfold Iterator.collect.default at listed
    change alloc.vec.FromIteratorVec.from_iter _ _ = _ at listed
    unfold alloc.vec.FromIteratorVec.from_iter at listed
    obtain ⟨it, h1, listed⟩ := bound listed
    obtain ⟨list, h2, _⟩ := bound listed
    cases ok_inj h1
    exact fun x mem => tested (fun x b f' h => (keeps x b f' h).1) yields h2 x (by simpa using mem)
  have some_ := yields.filter tables.Tables.layout.closure.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeBool objects key (fun x mem => by
    obtain ⟨b, h⟩ := all x (by simpa using mem)
    exact h.trans (by rw [(keeps _ _ _ h).2.1]))
  obtain ⟨w, run', is⟩ := some_.collect (Nat.le_trans (List.length_filter_le _ _) (by simp))
  have same : w = v := ok_inj (run'.symm.trans run)
  subst same
  have is : w.val = refs.val.filter key := by simpa using is
  rw [is]
  refine ⟨List.length_filter_le _ _, fun r mem => ?_, fun r mem s ⟨o, a, b, kind⟩ => List.mem_filter.mpr ⟨mem, by simp [key, a, b, kind]⟩⟩
  obtain ⟨mem, yes⟩ := List.mem_filter.mp mem
  obtain ⟨b, h⟩ := all r mem
  obtain ⟨s, there⟩ := (keeps _ _ _ h).2.2
  obtain ⟨o, a, b⟩ := Option.bind_eq_some_iff.mp there
  exact ⟨s, o, a, b, by
    simpa only [key, there, Option.map_some, Option.getD_some, decide_eq_true_eq] using yes⟩

/-- No object defines the table of functions. -/
theorem named_ok (objects : Objects (σ := σ)) (type_maps : Slice (alloc.vec.Vec Std.U32)) (refs : Slice Ref) (base : Std.U32)
    (definitions : alloc.vec.Vec TableType) (values : List (Ref × Std.U32)) :
    Gives (tables.define objects type_maps refs base definitions values) fun r => r.1 = .Ok () →
      ∀ q ∈ refs.val, ∀ s, Table objects q s → bald_wasm_object.object.Symbol.undefined s = ok false → s.name ≠ functions := by
  unfold tables.define
  refine Gives.step fun ps none_ => Gives.step fun it iter => ?_
  cases ok_inj iter
  unfold tables.define_loop
  refine Gives.loops (inv := fun x => x.1.slice = refs ∧ ∀ (j : Nat) q, j < x.1.i → refs.val[j]? = some q → ∀ s, Table objects q s →
    bald_wasm_object.object.Symbol.undefined s = ok false → s.name ≠ functions) ?_ ⟨rfl, by simp⟩
  rintro ⟨it, defs, vals, places⟩ ⟨slice, all⟩
  simp only at slice all
  unfold tables.define_loop.body
  refine Gives.step fun ⟨o, it1⟩ next => ?_
  obtain ⟨slice', ends, more⟩ := next_element _ next
  cases o with
  | none =>
    have over := (ends rfl).1
    rw [slice] at over
    exact Gives.ret fun _ q mem => by
      obtain ⟨j, at_⟩ := List.getElem?_of_mem mem
      exact all j q (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 over) at_
  | some r =>
    obtain ⟨here, moved⟩ := more _ rfl
    rw [slice] at here
    simp only at slice' moved
    refine Gives.step fun ob o1 => Gives.step fun s sym => ?_
    have o1 := object_is o1
    have sym := got _ sym
    have go : (s.kind = 5#u8 → bald_wasm_object.object.Symbol.undefined s = ok false → s.name ≠ functions) → it1.slice = refs ∧
        ∀ (j : Nat) q, j < it1.i → refs.val[j]? = some q → ∀ s, Table objects q s →
          bald_wasm_object.object.Symbol.undefined s = ok false → s.name ≠ functions := by
      refine fun this => ⟨slice'.trans slice, fun j q small at_ t is => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (moved ▸ small)) with l | l
      · exact all j q l at_ t is
      · subst l
        cases at_.symm.trans here
        obtain ⟨o', a, b, c⟩ := is
        cases a.symm.trans o1
        cases b.symm.trans sym
        exact this c
    split
    next kind =>
      refine Gives.step fun u und => ?_
      cases u with
      | true => exact Gives.ret (go fun _ no => by cases ok_inj (no.symm.trans und))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Gives.step fun ne ne_ => Gives.step fun b not_ => ?_
        cases b with
        | true =>
          simp only [↓reduceIte]
          exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret (by nofun)
        | false =>
          have other : s.name ≠ functions := by
            simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEqStr, core.cmp.PartialEq.ne.default, functions_eq] at ne_
            simp only [anyhow.__private.not, Bool.Insts.Anyhow__privateNotBool, Bool.Insts.Anyhow__privateNotBool.not] at not_
            intro e
            simp_all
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
            exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret (go fun _ _ => other)
    next kind => exact Gives.ret (go fun h => absurd h kind)

/-- The symbols of the list with the name of the table of functions get its number, and others keep theirs. -/
theorem name_ok (objects : Objects (σ := σ)) (refs : alloc.vec.Vec Ref) (index : Std.U32) (values : List (Ref × Std.U32)) (tables_ : ∀ r ∈ refs.val, ∃ s, Table objects r s) :
    Gives (tables.Tables.layout_loop0_loop1 refs objects values index) fun out =>
      (∀ r ∈ refs.val, ∀ s, Table objects r s → s.name = functions → held out r = some index) ∧
      ∀ r, (∀ s, Table objects r s → s.name ≠ functions) → held out r = held values r := by
  unfold tables.Tables.layout_loop0_loop1
  refine Gives.loops (inv := fun x => ∃ rest, (IteratorVecIntoIter Ref).Yields x.1 rest ∧ (∀ r ∈ rest, r ∈ refs.val) ∧
    (∀ r ∈ refs.val, r ∈ rest ∨ ∀ s, Table objects r s → s.name = functions → held x.2 r = some index) ∧
      ∀ r, (∀ s, Table objects r s → s.name ≠ functions) → held x.2 r = held values r) ?_
    ⟨refs.val, .ofVec refs, fun _ h => h, fun _ h => .inl h, fun _ _ => rfl⟩
  rintro ⟨it, vals⟩ ⟨rest, yields, sub, all, kept⟩
  simp only at yields all kept
  unfold tables.Tables.layout_loop0_loop1.body
  cases yields with
  | @nil _ j stop =>
    refine Gives.step fun x next => ?_
    cases ok_inj (stop.symm.trans next)
    exact Gives.ret ⟨fun r mem => (all r mem).resolve_left (by simp), kept⟩
  | @cons _ j r rest step more =>
    refine Gives.step fun x next => ?_
    cases ok_inj (step.symm.trans next)
    have here := sub r (by simp)
    have sub : ∀ q ∈ rest, q ∈ refs.val := fun q mem => sub q (List.mem_cons_of_mem _ mem)
    refine Gives.step fun ob o1 => Gives.step fun s sym => ?_
    have o1 := object_is o1
    have sym := got _ sym
    obtain ⟨t, ob', a, b, kind⟩ := tables_ r here
    cases a.symm.trans o1
    cases b.symm.trans sym
    have only_ : ∀ t, Table objects r t → t = s := by
      rintro t ⟨o', a, b, _⟩
      cases a.symm.trans o1
      cases b.symm.trans sym
      rfl
    rw [functions_eq]
    refine Gives.step fun b is => ?_
    cases ok_inj is
    split
    next same =>
      have same := of_decide_eq_true same
      refine Gives.step fun ⟨old, vals1⟩ put => Gives.ret ?_
      have put : vals1 = (r, index) :: vals := insert_is _ put
      refine ⟨rest, more, sub, fun q mem => ?_, fun q no => ?_⟩
      · by_cases e : r = q
        · exact .inr fun _ _ _ => by simp [put, held_cons, e]
        · rcases all q mem with h | h
          · rcases List.mem_cons.mp h with rfl | h
            · exact absurd rfl e
            · exact .inl h
          · exact .inr fun t is n => by simp only [put, held_cons]; rw [ite_eq_right e]; exact h t is n
      · simp only [put, held_cons]
        rw [ite_eq_right (by rintro rfl; exact no s ⟨ob, o1, sym, kind⟩ same)]
        exact kept q no
    next other =>
      have other : s.name ≠ functions := by simpa using other
      refine Gives.ret ⟨rest, more, sub, fun q mem => ?_, kept⟩
      rcases all q mem with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr fun t is n => absurd (only_ t is ▸ n) other
        · exact .inl h
      · exact .inr h

/-- The Rust has this loop once, and its translation four times. -/
theorem same_loops : tables.Tables.layout_loop0_loop2 (σ := σ) = tables.Tables.layout_loop0_loop1 ∧ tables.Tables.layout_loop0_loop3 (σ := σ) = tables.Tables.layout_loop0_loop1 ∧
    tables.Tables.layout_loop0_loop4 (σ := σ) = tables.Tables.layout_loop0_loop1 := ⟨rfl, rfl, rfl⟩

/-- What `Tables::layout` promises about the symbols `refs`, if the linker makes the table `indirect` of functions or imports it. -/
structure Laid (objects : Objects (σ := σ)) (type_maps : Slice (alloc.vec.Vec Std.U32)) (refs : List Ref) (indirect : Option (Bool × TableType)) (t : tables.Tables) :
    Prop where
  /-- A table that an object defines comes after all imports. It isn't the table of functions. -/
  defined : ∀ r ∈ refs, ∀ k, defines objects r k → ∃ v, held t.values r = some v ∧ t.imports.val.length ≤ v.val ∧
    v.val < t.imports.val.length+t.definitions.val.length ∧ t.indirect ≠ some v
  apart : ∀ r ∈ refs, ∀ q ∈ refs, ∀ k l, defines objects r k → defines objects q l → held t.values r = held t.values q → k = l
  /-- Another table that nothing defines is an import with the same elements and width. It isn't the table of functions either. -/
  refers : ∀ r ∈ refs, ∀ s m_ index, Table objects r s → Refers objects r m_ index → ∃ v x ty, held t.values r = some v ∧ t.imports.val[v.val]? = some x ∧
    tables.output_type objects type_maps r index = ok (.Ok ty) ∧ x.2.element = ty.element ∧ x.2.wide = ty.wide ∧ t.indirect ≠ some v
  one : ∀ r ∈ refs, ∀ q ∈ refs, ∀ s u m_ i j, Table objects r s → Table objects q u → Refers objects r m_ i → Refers objects q m_ j →
    held t.values r = held t.values q
  /-- The symbols with the name of the table of functions have its number, if there is one. No object defines them. -/
  named : ∀ r ∈ refs, ∀ s, Table objects r s → s.name = functions → held t.values r = t.indirect ∧ bald_wasm_object.object.Symbol.undefined s ≠ ok false
  there : t.indirect.isSome = indirect.isSome
  imported : ∀ ty, indirect = some (true, ty) → t.indirect = some 0#u32 ∧
    t.imports.val[0]? = some ({ module := toStr "env", «name» := functions, ty := 0#u32 }, ty)
  made : ∀ ty, indirect = some (false, ty) → ∃ (v : Std.U32) (j : Nat), t.indirect = some v ∧ v.val = t.imports.val.length+j ∧ t.definitions.val[j]? = some ty

/-- What the steps of `layout` say, together. `v`, `o` and `own` are what it starts with, and `before` and `after` where the table of functions goes. -/
theorem whole {objects : Objects (σ := σ)} {type_maps : Slice (alloc.vec.Vec Std.U32)} {refs ts : Slice Ref} {names : Option Names} {indirect : Option (Bool × TableType)}
    {v v1 v2 : alloc.vec.Vec (Import × TableType)} {v3 v4 v5 : alloc.vec.Vec TableType} {o o1 o2 : Option Std.U32} {own before after : Option TableType} {base : Std.U32}
    {hm1 hm2 hm3 : List (Ref × Std.U32)} {places1 names1 places2 new1 new2 new3}
    (start : (∀ ty, indirect = some (true, ty) → v.val = [({ module := toStr "env", «name» := functions, ty := 0#u32 }, ty)] ∧ o = some 0#u32 ∧ own = none) ∧
      (∀ ty, indirect = some (false, ty) → v.val = [] ∧ o = none ∧ own = some ty) ∧ (indirect = none → v.val = [] ∧ o = none ∧ own = none))
    (all : ∀ r ∈ refs.val, ∀ s, Table objects r s → r ∈ ts.val)
    (whole1 : v1.val = v.val ++ new1) (num : Numbered objects type_maps names ts.val v.val.length ts.val.length v1.val [] hm1 places1 names1)
    (whole2 : v2.val = v1.val ++ new2) (base_ : base.val = v2.val.length)
    (split_ : before = none ∧ after = own ∨ before = own ∧ after = none)
    (put : before = none ∧ v3.val = [] ∧ o1 = o ∨ ∃ ty, before = some ty ∧ v3.val = [ty] ∧ o1 = some base)
    (whole3 : v4.val = v3.val ++ new3) (kept : ∀ q, (∀ k, ¬ defines objects q k) → held hm2 q = held hm1 q)
    (placed : Placed objects ts.val base.val v3.val.length ts.val.length v4.val.length hm2 places2)
    (named : ∀ q ∈ ts.val, ∀ s, Table objects q s → bald_wasm_object.object.Symbol.undefined s = ok false → s.name ≠ functions)
    (last : after = none ∧ v5 = v4 ∧ o2 = o1 ∨ ∃ ty i, after = some ty ∧ v5.val = v4.val ++ [ty] ∧ o2 = some i ∧ i.val = v2.val.length+v4.val.length)
    (final : o2 = none ∧ hm3 = hm2 ∨ ∃ index, o2 = some index ∧ (∀ r ∈ ts.val, ∀ s, Table objects r s → s.name = functions → held hm3 r = some index) ∧
      ∀ r, (∀ s, Table objects r s → s.name ≠ functions) → held hm3 r = held hm2 r) :
    Laid objects type_maps refs.val indirect { imports := v2, definitions := v5, values := hm3, indirect := o2 } := by
  have facts : (indirect = none → o2 = none) ∧
      (∀ ty, indirect = some (true, ty) → o2 = some 0#u32 ∧ v1.val[0]? = some ({ module := toStr "env", «name» := functions, ty := 0#u32 }, ty)) ∧
      ∀ ty, indirect = some (false, ty) → ∃ (i : Std.U32) (j : Nat), o2 = some i ∧ i.val = v2.val.length+j ∧ v5.val[j]? = some ty ∧ (j < v3.val.length ∨ v4.val.length ≤ j) := by
    refine ⟨fun e => ?_, fun ty e => ?_, fun ty e => ?_⟩
    · obtain ⟨_, rfl, rfl⟩ := start.2.2 e
      rcases split_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases put with ⟨_, _, rfl⟩ | ⟨_, no, _⟩ <;> rcases last with ⟨_, _, rfl⟩ | ⟨_, _, no', _⟩ <;>
        first | rfl | cases no | cases no'
    · obtain ⟨here, rfl, rfl⟩ := start.1 ty e
      refine ⟨?_, by rw [whole1, here]; rfl⟩
      rcases split_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases put with ⟨_, _, rfl⟩ | ⟨_, no, _⟩ <;> rcases last with ⟨_, _, rfl⟩ | ⟨_, _, no', _⟩ <;>
        first | rfl | cases no | cases no'
    · obtain ⟨_, rfl, rfl⟩ := start.2.1 ty e
      rcases split_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases last with ⟨no, _⟩ | ⟨ty', i, same_, whole5, rfl, i_⟩
        · cases no
        cases same_
        exact ⟨i, v4.val.length, rfl, i_, by rw [whole5]; simp, .inr (Nat.le_refl _)⟩
      · rcases put with ⟨no, _⟩ | ⟨ty', same_, whole, rfl⟩
        · cases no
        cases same_
        rcases last with ⟨_, rfl, rfl⟩ | ⟨_, _, no, _⟩
        · exact ⟨base, 0, rfl, by omega, by rw [whole3, whole]; rfl, .inl (by rw [whole]; exact Nat.zero_lt_one)⟩
        · cases no
  have long : v4.val.length ≤ v5.val.length := by
    rcases last with ⟨_, rfl, _⟩ | ⟨_, _, _, e, _⟩
    · exact Nat.le_refl _
    · rw [e]; simp
  have wide : v1.val.length ≤ v2.val.length := by rw [whole2]; simp
  have there : o2.isSome = indirect.isSome := by
    rcases indirect with _ | ⟨_ | _, ty⟩
    · rw [facts.1 rfl]; rfl
    · obtain ⟨_, _, e, _⟩ := facts.2.2 ty rfl; rw [e]; rfl
    · rw [(facts.2.1 ty rfl).1]; rfl
  -- An own table is not the table of functions, nor is an import that some name has.
  have not_own : ∀ (w i : Std.U32), v3.val.length ≤ i.val → i.val < v4.val.length → w.val = v2.val.length+i.val → o2 ≠ some w := by
    intro w i low high at_ e
    rcases indirect with _ | ⟨_ | _, ty⟩
    · rw [facts.1 rfl] at e; cases e
    · obtain ⟨i', j, e', k, _, k'⟩ := facts.2.2 ty rfl
      cases e.symm.trans e'
      omega
    · have := facts.2.1 ty rfl
      cases e.symm.trans this.1
      have := (List.getElem?_eq_some_iff.mp this.2).1
      have zero : (0#u32 : Std.U32).val = 0 := rfl
      omega
  have not_import : ∀ w : Std.U32, v.val.length ≤ w.val → w.val < v1.val.length → o2 ≠ some w := by
    intro w low high e
    rcases indirect with _ | ⟨_ | _, ty⟩
    · rw [facts.1 rfl] at e; cases e
    · obtain ⟨i', j, e', k, _, k'⟩ := facts.2.2 ty rfl
      cases e.symm.trans e'
      omega
    · cases e.symm.trans (facts.2.1 ty rfl).1
      rw [(start.1 ty rfl).1] at low
      simp at low
  have own_ : ∀ r ∈ ts.val, ∀ k, defines objects r k → ∃ i w, (k, i) ∈ places2 ∧ held hm2 r = some w ∧ w.val = v2.val.length+i.val := by
    intro r mem k d
    obtain ⟨j, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨i, w, a, b, c⟩ := placed.value j r k (List.getElem?_eq_some_iff.mp at_).1 at_ d
    exact ⟨i, w, a, b, by omega⟩
  have import_ : ∀ r ∈ ts.val, ∀ m_ index, Refers objects r m_ index → ∃ w x ty, held hm2 r = some w ∧ held names1 m_ = some w ∧ v.val.length ≤ w.val ∧
      v1.val[w.val]? = some x ∧ tables.output_type objects type_maps r index = ok (.Ok ty) ∧ x.2.element = ty.element ∧ x.2.wide = ty.wide := by
    intro r mem m_ index d
    obtain ⟨j, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨w, x, ty, a, b, c, e, f, g⟩ := num.value j r m_ index (List.getElem?_eq_some_iff.mp at_).1 at_ d
    refine ⟨w, x, ty, ?_, b, (num.first m_ w b).1, c, e, f, g⟩
    rw [kept r, a]
    rintro k ⟨o, s, a, b, _, no, _⟩
    obtain ⟨o', s', a', b', yes, _⟩ := d
    cases a.symm.trans a'
    cases b.symm.trans b'
    cases ok_inj (no.symm.trans yes)
  have only_ : ∀ {r : Ref} {s t}, Table objects r s → Table objects r t → t = s := by
    rintro r s t ⟨o, a, b, _⟩ ⟨o', a', b', _⟩
    cases a.symm.trans a'
    cases b.symm.trans b'
    rfl
  have finish : ∀ hm3 : List (Ref × Std.U32), (∀ r ∈ ts.val, ∀ s, Table objects r s → s.name = functions → held hm3 r = o2) →
      (∀ r, (∀ s, Table objects r s → s.name ≠ functions) → held hm3 r = held hm2 r) →
      Laid objects type_maps refs.val indirect { imports := v2, definitions := v5, values := hm3, indirect := o2 } := by
    intro hm3 yes no
    have own3 : ∀ r ∈ refs.val, ∀ k, defines objects r k → ∃ i w, (k, i) ∈ places2 ∧ held hm3 r = some w ∧ w.val = v2.val.length+i.val := by
      rintro r mem k d
      obtain ⟨o, s, a, b, kind, und, _⟩ := id d
      have is : Table objects r s := ⟨o, a, b, kind⟩
      have mem := all r mem s is
      rw [no r fun t it => only_ is it ▸ named r mem s is und]
      exact own_ r mem k d
    have import3 : ∀ r ∈ refs.val, ∀ s m_ index, Table objects r s → Refers objects r m_ index → ∃ w x ty, held hm3 r = some w ∧ held names1 m_ = some w ∧
        v.val.length ≤ w.val ∧ v1.val[w.val]? = some x ∧ tables.output_type objects type_maps r index = ok (.Ok ty) ∧ x.2.element = ty.element ∧
        x.2.wide = ty.wide := by
      rintro r mem s m_ index is d
      have mem := all r mem s is
      obtain ⟨o', s', a', b', _, e, _, ne⟩ := id d
      rw [no r fun t it => ?_]
      · exact import_ r mem m_ index d
      · obtain ⟨o, a, b, _⟩ := it
        cases a.symm.trans a'
        cases b.symm.trans b'
        rw [e]; exact ne
    refine ⟨fun r mem k d => ?_, fun r mr q mq k l dr dq e => ?_, fun r mem s m_ index is d => ?_, fun r mr q mq s u m_ i j is iu dr dq => ?_,
      fun r mem s is n => ?_, there, fun ty e => ?_, fun ty e => ?_⟩
    · obtain ⟨i, w, a, b, c⟩ := own3 r mem k d
      have := placed.within k i a
      exact ⟨w, b, by dsimp only; omega, by dsimp only; omega, not_own w i this.1 this.2 c⟩
    · obtain ⟨i, w, a, b, c⟩ := own3 r mr k dr
      obtain ⟨i', w', a', b', c'⟩ := own3 q mq l dq
      dsimp only at e
      rw [b, b'] at e
      cases e
      have : i = i' := UScalar.eq_of_val_eq (by omega)
      subst this
      exact placed.apart k l i a a'
    · obtain ⟨w, x, ty, a, _, low, b, c, f, g⟩ := import3 r mem s m_ index is d
      have small := (List.getElem?_eq_some_iff.mp b).1
      exact ⟨w, x, ty, a, by dsimp only; rw [whole2, List.getElem?_append_left small]; exact b, c, f, g, not_import w low small⟩
    · obtain ⟨w, _, _, a, b, _⟩ := import3 r mr s m_ i is dr
      obtain ⟨w', _, _, a', b', _⟩ := import3 q mq u m_ j iu dq
      cases b.symm.trans b'
      exact a.trans a'.symm
    · have mem := all r mem s is
      exact ⟨yes r mem s is n, fun und => named r mem s is und n⟩
    · obtain ⟨a, b⟩ := facts.2.1 ty e
      exact ⟨a, by dsimp only; rw [whole2, List.getElem?_append_left (List.getElem?_eq_some_iff.mp b).1]; exact b⟩
    · obtain ⟨i, j, a, b, c, _⟩ := facts.2.2 ty e
      exact ⟨i, j, a, b, c⟩
  rcases final with ⟨rfl, rfl⟩ | ⟨index, rfl, yes, no⟩
  · refine finish _ (fun r mem s is n => ?_) fun _ _ => rfl
    -- Nothing gave them a number.
    have quiet : ∀ k, ¬ defines objects r k := by
      rintro k ⟨o, s', a, b, kind, und, _⟩
      exact named r mem s' ⟨o, a, b, kind⟩ und (only_ is ⟨o, a, b, kind⟩ ▸ n)
    rw [kept r quiet, num.kept r]
    · rfl
    · rintro m_ index ⟨o, s', a, b, _, e, _, ne⟩
      obtain ⟨o', a', b', _⟩ := is
      cases a.symm.trans a'
      cases b.symm.trans b'
      exact ne (e ▸ n)
  · exact finish _ yes no

/-- What `layout`'s first loop returns: the tables, or an error. -/
def Post (objects : Objects (σ := σ)) (type_maps : Slice (alloc.vec.Vec Std.U32)) (refs : List Ref) (indirect : Option (Bool × TableType))
    (y : alloc.vec.Vec (Import × TableType) × alloc.vec.Vec TableType × List (Ref × Std.U32) × Option Std.U32 × Option (core.result.Result tables.Tables anyhow.Error) × Bool) : Prop :=
  (y.2.2.2.2.1 = none → Laid objects type_maps refs indirect { imports := y.1, definitions := y.2.1, values := y.2.2.1, indirect := y.2.2.2.1 }) ∧
    ∀ r, y.2.2.2.2.1 = some r → ∀ t, r ≠ .Ok t

/-- The search for an old object that needs the table of functions to come first. -/
theorem search_ok (it : core.slice.iter.Iter (bald_wasm_object.object.Object (σ := σ))) : Gives (tables.Tables.layout_loop0_loop0 it) fun y => ∀ r, y.2 = some r → ∀ t, r ≠ .Ok t := by
  unfold tables.Tables.layout_loop0_loop0
  refine Gives.loops (inv := fun _ => True) ?_ trivial
  intro it _
  unfold tables.Tables.layout_loop0_loop0.body
  refine Gives.step fun ⟨o, it1⟩ _ => ?_
  cases o with
  | none => exact Gives.ret nofun
  | some ob =>
    refine Gives.step fun r _ => Gives.step fun cf branch => ?_
    cases r with
    | Err e =>
      cases ok_inj branch
      refine Gives.step fun r2 bad => Gives.ret fun r is t eq => ?_
      cases is
      subst eq
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at bad
    | Ok yes =>
      cases ok_inj branch
      cases yes
      · exact Gives.ret trivial
      · exact Gives.ret nofun

set_option hygiene false in
/-- The end of `layout`, which its translation has several times. `split_` and `put` say where the table of functions goes. -/
macro "the_end " after:ident ", " o1:ident ", " split_:term ", " put:term ", " loop_:term : tactic => `(tactic| (
  refine Gives.step fun ⟨r3, v4, hm2⟩ def_ => ?_
  have named := named_ok objects type_maps _ base _ hm1 _ def_
  have def_ := define_ok objects type_maps _ base _ hm1 (by rw [base_, same]; have few3 := few3; omega) _ def_
  cases r3 with
  | Err e =>
    refine Gives.step fun cf branch => ?_
    cases ok_inj branch
    refine Gives.step fun r2 bad => Gives.ret ⟨nofun, fun r is t eq => ?_⟩
    cases is
    subst eq
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at bad
  | Ok u =>
  refine Gives.step fun cf branch => ?_
  cases ok_inj branch
  obtain ⟨⟨new3, whole3⟩, kept, places2, placed⟩ := def_ rfl
  have named := named rfl
  simp only at whole3 kept placed
  have most4 := placed.few.2
  rw [same] at most4
  refine Gives.step fun ⟨v5, o2⟩ last => ?_
  have last : $after = none ∧ v5 = v4 ∧ o2 = $o1 ∨ ∃ ty i, $after = some ty ∧ v5.val = v4.val ++ [ty] ∧ o2 = some i ∧ i.val = v2.val.length+v4.val.length := by
    cases $after:ident with
    | none => cases ok_inj last; exact .inl ⟨rfl, rfl, rfl⟩
    | some ty =>
      obtain ⟨i2, cast2, last⟩ := bound last
      obtain ⟨i3, sum, last⟩ := bound last
      obtain ⟨w, push, last⟩ := bound last
      have push := pushed _ push
      cases ok_inj last
      have i2_ : i2.val = v4.val.length := by
        rw [← ok_inj cast2, UScalar.cast_val_eq]
        have len : (alloc.vec.Vec.len v4).val = v4.val.length := by simp
        rw [len]
        exact Nat.mod_eq_of_lt (by show _ < 2^32; omega)
      exact .inr ⟨ty, i3, rfl, push, rfl, by rw [plus (x := base) (y := i2) (by omega) (by first | exact .inl sum | exact .inr sum), base_, i2_]⟩
  cases o2 with
  | none => exact Gives.ret ⟨fun _ => whole start all whole1 num whole2 base_ $split_ $put whole3 kept placed named last (.inl ⟨rfl, rfl⟩), nofun⟩
  | some index =>
    refine Gives.step fun it into => ?_
    cases ok_inj into
    refine Gives.step fun hm3 name_ => Gives.ret ⟨fun _ => ?_, nofun⟩
    have named_ := name_ok objects tabs index hm2 (same ▸ sound) hm3 (by first | exact name_ | (rw [$loop_:term] at name_; exact name_))
    rw [← same] at named_
    exact whole start all whole1 num whole2 base_ $split_ $put whole3 kept placed named last (.inr ⟨index, rfl, named_⟩)))

/-- Weak tables of a shared library are imported too. Then the numbers of defined tables follow, and that of the table of functions. -/
theorem rest_ok {objects : Objects (σ := σ)} {type_maps : Slice (alloc.vec.Vec Std.U32)} {refs : Slice Ref} {tabs : alloc.vec.Vec Ref} {names : Option Names}
    {indirect : Option (Bool × TableType)} {v v1 : alloc.vec.Vec (Import × TableType)} {o : Option Std.U32} {hm1 : List (Ref × Std.U32)} {places1 names1 new1}
    (start : (∀ ty, indirect = some (true, ty) → v.val = [({ module := toStr "env", «name» := functions, ty := 0#u32 }, ty)] ∧ o = some 0#u32) ∧
      (∀ ty, indirect = some (false, ty) → v.val = [] ∧ o = none) ∧ (indirect = none → v.val = [] ∧ o = none))
    (few : v.val.length ≤ 1) (room : 3*tabs.val.length+2 < 2^32)
    (sound : ∀ r ∈ (alloc.vec.Vec.deref tabs).val, ∃ s, Table objects r s) (all : ∀ r ∈ refs.val, ∀ s, Table objects r s → r ∈ (alloc.vec.Vec.deref tabs).val)
    (whole1 : v1.val = v.val ++ new1)
    (num : Numbered objects type_maps names (alloc.vec.Vec.deref tabs).val v.val.length (alloc.vec.Vec.deref tabs).val.length v1.val [] hm1 places1 names1) (shared : Bool) :
    Gives (tables.Tables.layout_loop0 ⟨⟨alloc.vec.Vec.deref tabs, 0⟩, shared⟩ objects type_maps indirect v1 (alloc.vec.Vec.new TableType) hm1 o tabs)
      (Post objects type_maps refs.val indirect) := by
  have same : (alloc.vec.Vec.deref tabs).val = tabs.val := by simp [alloc.vec.Vec.deref]
  have most : v1.val.length ≤ v.val.length+tabs.val.length := by have := num.few.2; rw [same] at this; exact this
  have first_ := (Iterator.Yields.ofSlice (alloc.vec.Vec.deref tabs) 0).filter
    tables.Tables.layout.closure_1.Insts.CoreOpsFunctionFnMutTupleShared6Shared4PairUsizeUsizeBool shared (fun _ => shared) (fun _ _ => rfl)
  unfold tables.Tables.layout_loop0
  refine Gives.loops (inv := fun x => ∃ rest, (IteratorFilter (IteratorSliceIter Ref)
      tables.Tables.layout.closure_1.Insts.CoreOpsFunctionFnMutTupleShared6Shared4PairUsizeUsizeBool).Yields x.1 rest ∧
      ∃ new2, x.2.val = v1.val ++ new2 ∧ new2.length+rest.length ≤ tabs.val.length) ?_
    ⟨_, first_, [], by simp, by rw [List.length_nil, Nat.zero_add]; exact Nat.le_trans (List.length_filter_le _ _) (by simp [same])⟩
  rintro ⟨it, v2⟩ ⟨rest, yields, new2, whole2, room2⟩
  simp only at yields whole2
  unfold tables.Tables.layout_loop0.body
  cases yields with
  | @cons _ j r rest step more =>
    refine Gives.step fun x next => ?_
    cases ok_inj (step.symm.trans next)
    simp only [List.length_cons] at room2
    have skip : ∃ rest, (IteratorFilter (IteratorSliceIter Ref)
      tables.Tables.layout.closure_1.Insts.CoreOpsFunctionFnMutTupleShared6Shared4PairUsizeUsizeBool).Yields j rest ∧
      ∃ new2, v2.val = v1.val ++ new2 ∧ new2.length+rest.length ≤ tabs.val.length := ⟨rest, more, new2, whole2, by omega⟩
    refine Gives.step fun ob _ => Gives.step fun s _ => Gives.step fun b _ => ?_
    split
    · exact Gives.ret skip
    refine Gives.step fun b _ => ?_
    split
    swap
    · exact Gives.ret skip
    refine Gives.step fun b _ => ?_
    split
    · exact Gives.ret skip
    refine Gives.step fun b _ => ?_
    split
    swap
    · exact Gives.ret skip
    refine Gives.step fun b _ => ?_
    split
    swap
    · exact Gives.ret skip
    refine Gives.step fun t _ => ?_
    cases t with
    | Err e =>
      refine Gives.step fun cf branch => ?_
      cases ok_inj branch
      refine Gives.step fun r2 bad => Gives.ret ⟨nofun, fun r is t eq => ?_⟩
      cases is
      subst eq
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at bad
    | Ok ty =>
      refine Gives.step fun cf branch => ?_
      cases ok_inj branch
      refine Gives.step fun v3 push => Gives.ret ?_
      have push := pushed _ push
      exact ⟨rest, more, new2 ++ [_], by rw [push, whole2, List.append_assoc], by simp; omega⟩
  | @nil _ j stop =>
    refine Gives.step fun x next => ?_
    cases ok_inj (stop.symm.trans next)
    simp only [List.length_nil, Nat.add_zero] at room2
    have few_ : v2.val.length ≤ 1+2*tabs.val.length := by rw [whole2, List.length_append]; omega
    dsimp only
    refine Gives.step fun base cast => ?_
    have base_ : base.val = v2.val.length := by
      rw [← ok_inj cast, UScalar.cast_val_eq]
      have len : (alloc.vec.Vec.len v2).val = v2.val.length := by simp
      rw [len]
      exact Nat.mod_eq_of_lt (by show _ < 2^32; omega)
    refine Gives.step fun chosen filtered => Gives.step fun own mapped => ?_
    have start : (∀ ty, indirect = some (true, ty) → v.val = [({ module := toStr "env", «name» := functions, ty := 0#u32 }, ty)] ∧ o = some 0#u32 ∧ own = none) ∧
        (∀ ty, indirect = some (false, ty) → v.val = [] ∧ o = none ∧ own = some ty) ∧ (indirect = none → v.val = [] ∧ o = none ∧ own = none) := by
      obtain ⟨imports, makes, neither⟩ := start
      rcases indirect with _ | ⟨_ | _, ty⟩
      · simp [core.option.Option.filter] at filtered
        subst filtered
        simp [core.option.Option.map] at mapped
        exact ⟨nofun, nofun, fun _ => ⟨(neither rfl).1, (neither rfl).2, mapped.symm⟩⟩
      · simp [core.option.Option.filter, tables.Tables.layout.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared4PairBoolTableTypeBool.call_once,
          Shared0Bool.Insts.CoreOpsBitNotBool.not] at filtered
        subst filtered
        simp [core.option.Option.map, tables.Tables.layout.closure_3.Insts.CoreOpsFunctionFnOnceTuplePairBoolTableTypeTableType.call_once] at mapped
        exact ⟨nofun, fun t e => by cases e; exact ⟨(makes ty rfl).1, (makes ty rfl).2, mapped.symm⟩, nofun⟩
      · simp [core.option.Option.filter, tables.Tables.layout.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared4PairBoolTableTypeBool.call_once,
          Shared0Bool.Insts.CoreOpsBitNotBool.not] at filtered
        subst filtered
        simp [core.option.Option.map] at mapped
        exact ⟨fun t e => by cases e; exact ⟨(imports ty rfl).1, (imports ty rfl).2, mapped.symm⟩, nofun, nofun⟩
    have empty : (alloc.vec.Vec.new TableType).val = [] := rfl
    generalize core.option.Option.is_some own = makes
    split
    · split
      · refine Gives.step fun it1 _ => Gives.step fun ⟨b1, _⟩ _ => ?_
        simp only [uncurry_apply_pair]
        split
        · refine Gives.step fun it2 _ => Gives.step fun ⟨first, o3⟩ search => ?_
          have search := search_ok _ _ search
          cases o3 with
          | some r => exact Gives.ret ⟨nofun, search⟩
          | none =>
            refine Gives.step fun ⟨before, after⟩ split_ => ?_
            have split_ : before = none ∧ after = own ∨ before = own ∧ after = none := by
              split at split_
              · cases ok_inj split_; exact .inr ⟨rfl, rfl⟩
              · cases ok_inj split_; exact .inl ⟨rfl, rfl⟩
            refine Gives.step fun ⟨v3, o1⟩ put => ?_
            have put : before = none ∧ v3.val = [] ∧ o1 = o ∨ ∃ ty, before = some ty ∧ v3.val = [ty] ∧ o1 = some base := by
              cases before with
              | none => cases ok_inj put; exact .inl ⟨rfl, rfl, rfl⟩
              | some ty =>
                obtain ⟨w, push, put⟩ := bound put
                have push := pushed _ push
                cases ok_inj put
                exact .inr ⟨ty, rfl, by rw [push]; rfl, rfl⟩
            have few3 : v3.val.length ≤ 1 := by rcases put with ⟨_, e, _⟩ | ⟨_, _, e, _⟩ <;> simp [e]
            the_end after, o1, split_, put, rfl
        -- Without that search, the table of functions comes last.
        · have few3 : (alloc.vec.Vec.new TableType).val.length ≤ 1 := Nat.zero_le _
          the_end own, o, (.inl ⟨rfl, rfl⟩), (.inl ⟨rfl, empty, rfl⟩), same_loops.1
      · have few3 : (alloc.vec.Vec.new TableType).val.length ≤ 1 := Nat.zero_le _
        the_end own, o, (.inl ⟨rfl, rfl⟩), (.inl ⟨rfl, empty, rfl⟩), same_loops.2.1
    · have few3 : (alloc.vec.Vec.new TableType).val.length ≤ 1 := Nat.zero_le _
      the_end own, o, (.inl ⟨rfl, rfl⟩), (.inl ⟨rfl, empty, rfl⟩), same_loops.2.2

/-- **Tables have numbers of their own.** The one of functions has the number that its symbols and calls get, and no other table has that. -/
theorem layout_ok (objects : Objects (σ := σ)) (type_maps : Slice (alloc.vec.Vec Std.U32)) (refs : Slice Ref) (names : Option Names)
    (indirect : Option (Bool × TableType)) (shared : Bool) (room : 3*refs.val.length+2 < 2^32) :
    Gives (tables.Tables.layout objects refs type_maps names indirect shared) fun r => ∀ t, r = .Ok t → Laid objects type_maps refs.val indirect t := by
  unfold tables.Tables.layout
  refine Gives.step fun hm new_ => ?_
  cases ok_inj new_
  refine Gives.step fun ⟨indirect1, v, o⟩ start => ?_
  have start : indirect1 = indirect ∧ (∀ ty, indirect = some (true, ty) → v.val = [({ module := toStr "env", «name» := functions, ty := 0#u32 }, ty)] ∧ o = some 0#u32) ∧
      (∀ ty, indirect = some (false, ty) → v.val = [] ∧ o = none) ∧ (indirect = none → v.val = [] ∧ o = none) := by
    rcases indirect with _ | ⟨_ | _, ty⟩
    · cases ok_inj start; simp
    · obtain ⟨⟨w, i⟩, inner, start⟩ := bound start
      cases ok_inj inner
      cases ok_inj start
      simp
    · obtain ⟨⟨w, i⟩, inner, start⟩ := bound start
      obtain ⟨tt, clone, inner⟩ := bound inner
      obtain ⟨x, push, inner⟩ := bound inner
      have clone := type_clone ty _ clone
      have push := pushed _ push
      cases ok_inj inner
      cases ok_inj start
      refine ⟨rfl, fun t e => ?_, by simp, by simp⟩
      cases e
      exact ⟨by rw [push, functions_is, clone]; rfl, rfl⟩
  obtain ⟨rfl, start⟩ := start
  have few : v.val.length ≤ 1 := by
    rcases indirect1 with _ | ⟨_ | _, ty⟩
    · simp [(start.2.2 rfl).1]
    · simp [(start.2.1 _ rfl).1]
    · simp [(start.1 _ rfl).1]
  refine Gives.step fun i0 a0 => Gives.step fun c a1 => Gives.step fun f a2 => Gives.step fun tabs some_ => ?_
  cases ok_inj a0
  cases ok_inj a1
  cases ok_inj a2
  obtain ⟨len, sound, all⟩ := symbols_ok objects refs some_
  have same : (alloc.vec.Vec.deref tabs).val = tabs.val := by simp [alloc.vec.Vec.deref]
  refine Gives.step fun ⟨r, v1, hm1⟩ first => ?_
  have first := imports_ok objects type_maps _ names v [] (by rw [same]; omega) _ first
  cases r with
  | Err e =>
    refine Gives.step fun cf branch => ?_
    cases ok_inj branch
    exact Gives.imp (p := fun r => ∀ t, r ≠ .Ok t) (fun x h t eq => by
      subst eq
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h) fun _ h t eq => absurd eq (h t)
  | Ok u =>
  refine Gives.step fun cf branch => ?_
  cases ok_inj branch
  obtain ⟨⟨new1, whole1⟩, places1, names1, num⟩ := first rfl
  simp only at whole1 num
  refine Gives.step fun i1 b0 => Gives.step fun f1 b1 => Gives.step fun ⟨v2, v3, hm2, o1, o2, b⟩ rest => ?_
  cases ok_inj b0
  cases ok_inj b1
  obtain ⟨good, bad⟩ := rest_ok (names := names) start few (by omega) (same ▸ sound) (same ▸ all) whole1 num shared _ rest
  cases o2 with
  | none => exact Gives.ret fun t e => by cases e; exact good rfl
  | some r =>
    cases b <;> exact Gives.ret fun t e => absurd e (bad r rfl t)

#print axioms search_ok
#print axioms rest_ok
#print axioms symbols_ok
#print axioms named_ok
#print axioms name_ok
#print axioms same_loops
#print axioms whole
#print axioms layout_ok
end WasmTableLaid
