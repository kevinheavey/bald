import WasmTablePlaces

/-! Tables that objects import. All references to one symbol have one number, which is the place of its import. Two imports have one place if and only
if module, name and type are the same. -/
open Aeneas Aeneas.Std Result bald_wasm_tables PartialLoop WasmTablePlaces
namespace WasmTableImports
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev TableType := bald_wasm_types.table_type.TableType
abbrev Import := bald_wasm_object.object.Import
/-- What tells an import from others: its module, its name and its type. -/
abbrev Shape := Str × Str × TableType
/-- For each symbol name, how the references to it are spelled, if some of them says. -/
abbrev Names := List (Str × (Std.U8 × Bool × Str × Option Str × (Std.Usize × Std.Usize)))

deriving instance DecidableEq for bald_wasm_types.table_type.TableType

theorem str_eq (a b : Str) : (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq).partialEqInst.eq a b = ok (decide (a = b)) := by
  by_cases e : a = b <;> simp [core.cmp.PartialEqShared, e]

theorem type_eq (a b : TableType) : bald_wasm_types.table_type.TableType.Insts.CoreCmpPartialEqTableType.eq a b = ok (decide (a = b)) := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  unfold bald_wasm_types.table_type.TableType.Insts.CoreCmpPartialEqTableType.eq
  by_cases e : a1 = b1 <;> by_cases f : a2 = b2 <;> by_cases g : a3 = b3 <;> cases a4 <;> cases b4 <;>
    simp [core.option.PartialEqOption.eq, e, f, g]

theorem shape_eq (a b : Shape) : (TupleVUT.Insts.CoreCmpEq (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq) (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq)
    bald_wasm_types.table_type.TableType.Insts.CoreCmpEq).partialEqInst.eq a b = ok (decide (a = b)) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  change core.tuple.PartialEqTriple.eq _ _ _ _ _ = _
  have last : bald_wasm_types.table_type.TableType.Insts.CoreCmpEq.partialEqInst.eq a3 b3 = ok (decide (a3 = b3)) := type_eq a3 b3
  by_cases e : a1 = b1 <;> by_cases f : a2 = b2 <;>
    simp [core.tuple.PartialEqTriple.eq, core.tuple.PartialEqPair.eq, core.cmp.PartialEqShared, e, f, show bald_wasm_types.table_type.TableType.Insts.CoreCmpPartialEqTableType.eq a3 b3 = _ from last]

theorem import_clone (i : Import) : bald_wasm_object.object.Import.Insts.CoreCloneClone.clone i = ok i := by
  simp [bald_wasm_object.object.Import.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone, lift]

theorem type_clone (t : TableType) : Gives (bald_wasm_types.table_type.TableType.Insts.CoreCloneClone.clone t) (· = t) := by
  intro r h
  obtain ⟨e, w, n, m⟩ := t
  cases m <;> simpa [bald_wasm_types.table_type.TableType.Insts.CoreCloneClone.clone, core.option.CloneOption.clone, lift, eq_comm] using h

/-- Module and name of an import, as the references to symbol `name` have it together. -/
def spelled (names : Option Names) (m_ : Str) (own : Import) : Str × Str :=
  match names.bind (held · m_) with
  | none => (own.module, own.name)
  | some (_, _, module, other, _) => (module, other.getD own.name)

/-- Symbol `r` refers to table `name`, which nothing defines. -/
def Refers (objects : Objects (σ := σ)) (r : Ref) (m_ : Str) (index : Std.U32) : Prop :=
  ∃ o s, objects.val[r.1.val]? = some o ∧ o.symbols.val[r.2.val]? = some s ∧ bald_wasm_object.object.Symbol.undefined s = ok true ∧
    s.name = m_ ∧ s.index = index ∧ m_ ≠ toStr "__indirect_function_table"

theorem Refers.one {objects : Objects (σ := σ)} {r : Ref} {a b : Str} {i j : Std.U32} (h : Refers objects r a i) (g : Refers objects r b j) : a = b ∧ i = j := by
  obtain ⟨o, s, x, y, _, rfl, rfl, _⟩ := h
  obtain ⟨o', s', x', y', _, rfl, rfl, _⟩ := g
  cases x.symm.trans x'
  cases y.symm.trans y'
  exact ⟨rfl, rfl⟩

def shape (x : Import × TableType) : Shape := (x.1.module, x.1.name, x.2)

/-- What is known after the first `n` symbols. `symbols` has the number of each name and `places` of each shape. `old` imports came before. -/
structure Numbered (objects : Objects (σ := σ)) (type_maps : Slice (alloc.vec.Vec Std.U32)) (names : Option Names) (refs : List Ref) (old n : Nat)
    (imports : List (Import × TableType)) (before values : List (Ref × Std.U32)) (places : List (Shape × Std.U32)) (symbols : List (Str × Std.U32)) : Prop where
  few : old ≤ imports.length ∧ imports.length ≤ old+n
  /-- The places of shapes, and nothing else, are those of new imports. -/
  place : ∀ k i, (k, i) ∈ places → old ≤ i.val ∧ ∃ x, imports[i.val]? = some x ∧ shape x = k
  one : ∀ k i j, (k, i) ∈ places → (k, j) ∈ places → i = j
  all : ∀ (p : Nat) x, old ≤ p → imports[p]? = some x → ∃ i, (shape x, i) ∈ places ∧ i.val = p
  /-- The number of a name is the place of the import that its first reference asks for. -/
  first : ∀ m_ v, held symbols m_ = some v → old ≤ v.val ∧ ∃ (r : Ref) (index : Std.U32) (o : bald_wasm_object.object.Object (σ := σ)) (own : Import) (x : Import × TableType),
    r ∈ refs ∧ Refers objects r m_ index ∧ objects.val[r.1.val]? = some o ∧ o.tables.val[index.val]? = some own ∧ imports[v.val]? = some x ∧
      (x.1.module, x.1.name) = spelled names m_ own ∧ tables.output_type objects type_maps r index = ok (.Ok x.2)
  /-- A reference has the number of its name, and the kind of elements and width of the first one. -/
  value : ∀ (j : Nat) r m_ index, j < n → refs[j]? = some r → Refers objects r m_ index → ∃ v x t, held values r = some v ∧ held symbols m_ = some v ∧
    imports[v.val]? = some x ∧ tables.output_type objects type_maps r index = ok (.Ok t) ∧ x.2.element = t.element ∧ x.2.wide = t.wide
  kept : ∀ r, (∀ m_ index, ¬ Refers objects r m_ index) → held values r = held before r

theorem insert_is {K V : Type} [DecidableEq K] {eq : core.cmp.Eq K} (h1 : core.hash.Hash K) {h2 : core.hash.BuildHasher foldhash.fast.RandomState foldhash.fast.FoldHasher}
    {a : allocator_api2.stable.alloc.Allocator allocator_api2.stable.alloc.global.Global} {m : List (K × V)} {k : K} {v : V} {r}
    (h : hashbrown_1.map.HashMap.insert eq h1 h2 a m k v = ok r) : r.2 = (k, v) :: m := by
  unfold hashbrown_1.map.HashMap.insert at h
  obtain ⟨_, _, h⟩ := bound h
  cases ok_inj h; rfl

theorem get_is {V : Type} (m : List (Str × V)) (k : Str) : hashbrown_1.map.HashMap.get (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq)
      (Shared0T.Insts.CoreHashHash Str.Insts.CoreHashHash) foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
      allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator Str.Insts.CoreHashHash
      (equivalent.Equivalent.Blanket Str.Insts.CoreCmpEq (Shared0T.Insts.CoreBorrowBorrow Str)) m k = ok (held m k) := by
  unfold hashbrown_1.map.HashMap.get
  refine lookup (eq := fun q k => _) (fun a b => ?_) m k
  by_cases e : a = b <;>
    simp [equivalent.Equivalent.Blanket, equivalent.Equivalent.Blanket.equivalent, Shared0T.Insts.CoreBorrowBorrow, Shared0T.Insts.CoreBorrowBorrow.borrow, e]

/-- **References to one table have one number,** the place of its import after those that were there before. -/
theorem imports_ok (objects : Objects (σ := σ)) (type_maps : Slice (alloc.vec.Vec Std.U32)) (refs : Slice Ref) (names : Option Names)
    (imports : alloc.vec.Vec (Import × TableType)) (values : List (Ref × Std.U32)) (room : imports.val.length+refs.val.length < 2^32) :
    Gives (tables.define_imports objects type_maps refs names imports values) fun r => r.1 = .Ok () →
      (∃ new, r.2.1.val = imports.val ++ new) ∧
      ∃ places symbols, Numbered objects type_maps names refs.val imports.val.length refs.val.length r.2.1.val values r.2.2 places symbols := by
  unfold tables.define_imports
  refine Gives.step fun ps none_ => Gives.step fun ss none' => Gives.step fun it iter => ?_
  cases ok_inj none_
  cases ok_inj none'
  cases ok_inj iter
  unfold tables.define_imports_loop
  refine Gives.loops (inv := fun x => x.1.slice = refs ∧ x.1.i ≤ refs.val.length ∧ (∃ new, x.2.1.val = imports.val ++ new) ∧
    Numbered objects type_maps names refs.val imports.val.length x.1.i x.2.1.val values x.2.2.1 x.2.2.2.1 x.2.2.2.2) ?_
    ⟨rfl, Nat.zero_le _, ⟨[], by simp⟩, ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, by simp, by simp, fun p x le at_ => by
      have := (List.getElem?_eq_some_iff.mp at_).1; simp only at this; omega, by simp [held], by simp, fun _ _ => rfl⟩⟩
  rintro ⟨it, imps, vals, places, symbols⟩ ⟨slice, le, ⟨new, whole⟩, p⟩
  simp only at slice le whole p
  unfold tables.define_imports_loop.body
  refine Gives.step fun ⟨o, it1⟩ next => ?_
  obtain ⟨slice', ends, more⟩ := next_element _ next
  cases o with
  | none =>
    have := (ends rfl).1
    rw [slice] at this
    have e : it.i = refs.val.length := by omega
    exact Gives.ret fun _ => ⟨⟨new, whole⟩, places, symbols, e ▸ p⟩
  | some r =>
    obtain ⟨here, moved⟩ := more _ rfl
    rw [slice] at here
    simp only at slice' moved
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have few := p.few
    -- Another symbol changes nothing.
    have skip : (∀ m_ index, ¬ Refers objects r m_ index) →
        Numbered objects type_maps names refs.val imports.val.length it1.i imps.val values vals places symbols := by
      intro not_
      rw [moved]
      refine ⟨⟨few.1, by omega⟩, p.place, p.one, p.all, p.first, fun j q m_ index small at_ d => ?_, p.kept⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with l | l
      · exact p.value j q m_ index l at_ d
      · subst l
        cases at_.symm.trans here
        exact absurd d (not_ _ _)
    refine Gives.step fun ob o1 => Gives.step fun s sym => ?_
    have o1 : objects.val[r.1.val]? = some ob := by
      unfold Slice.index_usize at o1
      split at o1
      · simp at o1
      next z h => rw [← ok_inj o1]; simpa using h
    have sym := got _ sym
    refine Gives.step fun u und => ?_
    cases u with
    | false =>
      refine Gives.ret ⟨slice'.trans slice, by rw [moved]; exact lt, ⟨new, whole⟩, skip ?_⟩
      rintro m_ index ⟨o', s', a, b, c, _⟩
      cases a.symm.trans o1
      cases b.symm.trans sym
      cases ok_inj (c.symm.trans und)
    | true =>
      simp only [↓reduceIte]
      refine Gives.step fun b1 same => ?_
      rw [bald_wasm_types.table_type.INDIRECT] at same
      have same : b1 = decide (s.name = toStr "__indirect_function_table") := by
        by_cases e : s.name = toStr "__indirect_function_table" <;> simp_all [core.str.traits.PartialEqStr.eq]
      subst same
      by_cases table : s.name = toStr "__indirect_function_table"
      · simp only [table, decide_true, ↓reduceIte]
        refine Gives.ret ⟨slice'.trans slice, by rw [moved]; exact lt, ⟨new, whole⟩, skip ?_⟩
        rintro m_ index ⟨o', s', a, b, _, rfl, _, c⟩
        cases a.symm.trans o1
        cases b.symm.trans sym
        exact c table
      simp only [table, decide_false, Bool.false_eq_true, ↓reduceIte]
      have mine : Refers objects r s.name s.index := ⟨ob, s, o1, sym, und, rfl, rfl, table⟩
      refine Gives.step fun t typed => ?_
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
        refine Gives.step fun o2 look => ?_
        have look : held symbols s.name = o2 := ok_inj ((get_is symbols s.name).symm.trans look)
        -- What is left to say of both ways to a number.
        have finish : ∀ (imps1 : alloc.vec.Vec (Import × TableType)) (places1 : List (Shape × Std.U32)) (symbols1 : List (Str × Std.U32)) (v : Std.U32),
            (∃ new, imps1.val = imps.val ++ new ∧ new.length ≤ 1) →
            (∀ k i, (k, i) ∈ places1 → imports.val.length ≤ i.val ∧ ∃ x, imps1.val[i.val]? = some x ∧ shape x = k) →
            (∀ k i j, (k, i) ∈ places1 → (k, j) ∈ places1 → i = j) →
            (∀ (p : Nat) x, imports.val.length ≤ p → imps1.val[p]? = some x → ∃ i, (shape x, i) ∈ places1 ∧ i.val = p) →
            (∀ m_ w, held symbols m_ = some w → held symbols1 m_ = some w) → held symbols1 s.name = some v →
            (∀ m_ w, held symbols1 m_ = some w → held symbols m_ = some w ∨ m_ = s.name) →
            (imports.val.length ≤ v.val ∧ ∃ (r : Ref) (index : Std.U32) (o : bald_wasm_object.object.Object (σ := σ)) (own : Import) (x : Import × TableType),
              r ∈ refs.val ∧ Refers objects r s.name index ∧ objects.val[r.1.val]? = some o ∧ o.tables.val[index.val]? = some own ∧ imps1.val[v.val]? = some x ∧
                (x.1.module, x.1.name) = spelled names s.name own ∧ tables.output_type objects type_maps r index = ok (.Ok x.2) ∧
                x.2.element = ty.element ∧ x.2.wide = ty.wide) →
            it1.slice = refs ∧ it1.i ≤ refs.val.length ∧ (∃ new, imps1.val = imports.val ++ new) ∧
              Numbered objects type_maps names refs.val imports.val.length it1.i imps1.val values ((r, v) :: vals) places1 symbols1 := by
          rintro imps1 places1 symbols1 v ⟨grown, whole1, short⟩ place one all keep is_ back ⟨low, q, index, oq, own, x, qm, qr, qo, qt, at_, sp, out, el, wi⟩
          have stay : ∀ (i : Nat) x, imps.val[i]? = some x → imps1.val[i]? = some x := by
            intro i x h
            rw [whole1, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
          refine ⟨slice'.trans slice, by rw [moved]; exact lt, ⟨new ++ grown, by rw [whole1, whole, List.append_assoc]⟩, ?_⟩
          rw [moved]
          refine ⟨⟨by rw [whole1, List.length_append]; omega, by rw [whole1, List.length_append]; omega⟩, place, one, all, ?_, ?_, ?_⟩
          · intro m_ w h
            rcases back m_ w h with old | rfl
            · obtain ⟨a, r', i', o', own', x', b, c, d, e, f, g⟩ := p.first m_ w old
              exact ⟨a, r', i', o', own', x', b, c, d, e, stay _ _ f, g⟩
            · cases is_.symm.trans h
              exact ⟨low, q, index, oq, own, x, qm, qr, qo, qt, at_, sp, out⟩
          · intro j q' m_ index' small at' d
            by_cases e : r = q'
            · subst e
              obtain ⟨rfl, rfl⟩ := mine.one d
              exact ⟨v, x, ty, by rw [held_cons, ite_eq_left rfl], is_, at_, typed, el, wi⟩
            · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with l | l
              · obtain ⟨w, x', t', a, b, c, d', e'⟩ := p.value j q' m_ index' l at' d
                exact ⟨w, x', t', by rw [held_cons, ite_eq_right e]; exact a, keep _ _ b, stay _ _ c, d', e'⟩
              · subst l
                exact absurd (Option.some.inj (here.symm.trans at')) e
          · intro q' not_
            rw [held_cons, ite_eq_right fun e => not_ _ _ (e ▸ mine)]
            exact p.kept q' not_
        cases o2 with
        | some index =>
          obtain ⟨low, q, qi, oq, own, x, qm, qr, qo, qt, at_, sp, out⟩ := p.first _ _ look
          refine Gives.step fun i2 cast => Gives.step fun ⟨i3, first⟩ fetched => ?_
          have fetched := got _ fetched
          rw [show i2.val = index.val by rw [← ok_inj cast]; simp] at fetched
          cases at_.symm.trans fetched
          change Gives (if (first.element != ty.element) = true then _ else _) _
          split
          · exact Gives.step fun _ _ => Gives.ret (by nofun)
          next el =>
            split
            · exact Gives.step fun _ _ => Gives.ret (by nofun)
            next wi =>
              refine Gives.step fun ⟨old, vals1⟩ put => Gives.ret ?_
              have put := insert_is _ put
              simp only at put
              subst put
              exact finish imps places symbols index ⟨[], by simp, by simp⟩ p.place p.one p.all (fun _ _ h => h) look (fun _ _ h => .inl h)
                ⟨low, q, qi, oq, own, _, qm, qr, qo, qt, at_, sp, out, UScalar.eq_of_val_eq (by simpa using el), by simpa using wi⟩
        | none =>
          refine Gives.step fun i2 cast => Gives.step fun own fetched => Gives.step fun imp chosen => Gives.step fun tt cloned =>
            Gives.step fun ⟨index, places1, imps1⟩ interned => Gives.step fun ⟨_, symbols1⟩ put1 => Gives.step fun ⟨_, vals1⟩ put => Gives.ret ?_
          have fetched := got _ fetched
          rw [show i2.val = s.index.val by rw [← ok_inj cast]; simp] at fetched
          cases type_clone _ _ cloned
          have put := insert_is _ put
          have put1 := insert_is _ put1
          simp only at put put1
          subst put put1
          have chosen : (imp.module, imp.name) = spelled names s.name own := by
            cases names with
            | none =>
              have : own = imp := ok_inj ((import_clone own).symm.trans chosen)
              subst this; rfl
            | some m =>
              have chosen : bald_wasm_import_names.spelling m s.name own = ok imp := chosen
              unfold bald_wasm_import_names.spelling at chosen
              rw [get_is] at chosen
              obtain ⟨o, e, chosen⟩ := bound chosen
              have e := ok_inj e
              unfold spelled
              simp only [Option.bind_some, e]
              cases o with
              | none =>
                have : own = imp := ok_inj ((import_clone own).symm.trans chosen)
                subst this; rfl
              | some t =>
                obtain ⟨_, _, module, other, _⟩ := t
                obtain ⟨n, un, chosen⟩ := bound chosen
                obtain ⟨c, cl, chosen⟩ := bound chosen
                cases ok_inj ((import_clone own).symm.trans cl)
                have := ok_inj chosen
                subst this
                have un := ok_inj un
                subst un
                cases other <;> rfl
          have fresh_name := look
          have held1 : held ((s.name, index) :: symbols) s.name = some index := by rw [held_cons, ite_eq_left rfl]
          have keep : ∀ m_ w, held symbols m_ = some w → held ((s.name, index) :: symbols) m_ = some w := by
            intro m_ w h
            rw [held_cons, ite_eq_right]
            · exact h
            · rintro rfl; rw [fresh_name] at h; cases h
          have back : ∀ m_ w, held ((s.name, index) :: symbols) m_ = some w → held symbols m_ = some w ∨ m_ = s.name := by
            intro m_ w h
            rw [held_cons] at h
            split at h
            next e => exact .inr e.symm
            · exact .inl h
          have done_ : ∀ x : Import × TableType, imps1.val[index.val]? = some x → shape x = (imp.module, imp.name, ty) → imports.val.length ≤ index.val →
              (imports.val.length ≤ index.val ∧ ∃ (r : Ref) (i : Std.U32) (o : bald_wasm_object.object.Object (σ := σ)) (own : Import) (x : Import × TableType),
              r ∈ refs.val ∧ Refers objects r s.name i ∧ objects.val[r.1.val]? = some o ∧ o.tables.val[i.val]? = some own ∧ imps1.val[index.val]? = some x ∧
                (x.1.module, x.1.name) = spelled names s.name own ∧ tables.output_type objects type_maps r i = ok (.Ok x.2) ∧
                x.2.element = ty.element ∧ x.2.wide = ty.wide) := by
            rintro ⟨x1, x2⟩ at_ sh low
            simp only [shape, Prod.mk.injEq] at sh
            obtain ⟨m, n, rfl⟩ := sh
            exact ⟨low, r, s.index, ob, own, _, List.mem_of_getElem? here, mine, o1, fetched, at_, by simp only [m, n]; exact chosen, typed, rfl, rfl⟩
          unfold bald_wasm_values.numbers.intern at interned
          rw [lookup shape_eq] at interned
          obtain ⟨found, e, interned⟩ := bound interned
          have e := ok_inj e
          cases found with
          | some q =>
            cases ok_inj interned
            obtain ⟨low, x, at_, sh⟩ := p.place _ _ (held_mem e)
            exact finish imps places _ index ⟨[], by simp, by simp⟩ p.place p.one p.all keep held1 back (done_ x at_ sh low)
          | none =>
            obtain ⟨q, cast, interned⟩ := bound interned
            obtain ⟨x, made, interned⟩ := bound interned
            obtain ⟨d, push, interned⟩ := bound interned
            cases ok_inj interned
            have made : (imp, ty) = x := ok_inj made
            subst made
            have push := pushed _ push
            have at_ : index.val = imps.val.length := by
              rw [← ok_inj cast, UScalar.cast_val_eq]
              have len : (alloc.vec.Vec.len imps).val = imps.val.length := by simp
              rw [len]
              exact Nat.mod_eq_of_lt (by show _ < 2^32; omega)
            have here1 : imps1.val[index.val]? = some (imp, ty) := by rw [push, at_]; simp
            refine finish imps1 _ _ index ⟨[(imp, ty)], push, by simp⟩ ?_ ?_ ?_ keep held1 back (done_ _ here1 rfl (by omega))
            · intro k i h
              rcases List.mem_cons.mp h with h | h
              · cases h
                exact ⟨by omega, _, here1, rfl⟩
              · obtain ⟨a, x, b, c⟩ := p.place k i h
                exact ⟨a, x, by rw [push, List.getElem?_append_left (List.getElem?_eq_some_iff.mp b).1]; exact b, c⟩
            · intro k i j hi hj
              rcases List.mem_cons.mp hi with hi | hi <;> rcases List.mem_cons.mp hj with hj | hj
              · cases hi; cases hj; rfl
              · cases hi; exact absurd hj (held_none e _)
              · cases hj; exact absurd hi (held_none e _)
              · exact p.one k i j hi hj
            · intro q x low h
              rcases Nat.lt_or_ge q imps.val.length with l | l
              · rw [push, List.getElem?_append_left l] at h
                obtain ⟨i, a, b⟩ := p.all q x low h
                exact ⟨i, List.mem_cons_of_mem _ a, b⟩
              · rw [push, List.getElem?_append_right l] at h
                have small := (List.getElem?_eq_some_iff.mp h).1
                have e : q = imps.val.length := by simp at small; omega
                subst e
                have : (imp, ty) = x := by simpa using h
                subst this
                exact ⟨index, by simp [shape], at_⟩

/-- So imports of one shape have one number. -/
theorem Numbered.shapes {objects : Objects (σ := σ)} {type_maps names refs old n imports before values places symbols}
    (h : Numbered objects type_maps names refs old n imports before values places symbols) {p q : Nat} {x y : Import × TableType} (hp : old ≤ p) (hq : old ≤ q)
    (px : imports[p]? = some x) (qy : imports[q]? = some y) (same : shape x = shape y) : p = q := by
  obtain ⟨i, a, rfl⟩ := h.all p x hp px
  obtain ⟨j, b, rfl⟩ := h.all q y hq qy
  rw [h.one _ _ _ a (same ▸ b)]

#print axioms imports_ok
#print axioms Numbered.shapes
end WasmTableImports
