import WasmExportRow

/-! All exports that `bald_wasm_image_sections` makes, each with what it is for. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow
namespace WasmExportList
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A loop over a list. `P` relates the items to come, the state and the result. -/
theorem walk {T I B R : Type} {view : I → List T} {body : I × B → Result (ControlFlow (I × B) R)} (P : List T → B → R → Prop)
    (stop : ∀ i b r, view i = [] → body (i,b) = ok r → ∃ x, r = done x ∧ P [] b x)
    (step : ∀ i b r t ts, view i = t :: ts → body (i,b) = ok r →
      (∃ x, r = done x ∧ P (t :: ts) b x) ∨ ∃ j c, r = cont (j,c) ∧ view j = ts ∧ ∀ x, P ts c x → P (t :: ts) b x) :
    ∀ ts i b x, view i = ts → loop body (i,b) = ok x → P ts b x := by
  intro ts
  induction ts with
  | nil =>
    intro i b x here run
    rw [loop.eq_def] at run
    obtain ⟨r,go,rest⟩ : ∃ r, body (i,b) = ok r ∧ _ := bind_ok.mp run
    obtain ⟨y,rfl,holds⟩ := stop _ _ _ here go
    cases same rest
    exact holds
  | cons t ts ih =>
    intro i b x here run
    rw [loop.eq_def] at run
    obtain ⟨r,go,rest⟩ : ∃ r, body (i,b) = ok r ∧ _ := bind_ok.mp run
    rcases step _ _ _ _ _ here go with ⟨y,rfl,holds⟩ | ⟨j,c,rfl,next,back⟩
    · cases same rest
      exact holds
    · exact back _ (ih _ _ _ next rest)

abbrev Ref := Std.Usize × Std.Usize

/-- Global number `index` starts with this address and is a constant. `globals` are the module's own. -/
def Points (a : exports.Addresses) (globals : List Global) (index address : Nat) : Prop :=
  ∃ k g, index = (a.imported.val+k)%2^32 ∧ globals[k]? = some g ∧ Holds a address false g

theorem Points.more {a globals index address} (h : Points a globals index address) (rest : List Global) :
    Points a (globals ++ rest) index address := by
  obtain ⟨k,g,e,at_,holds⟩ := h
  exact ⟨k,g,e,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_,holds⟩

/-- What the export of a symbol refers to: its kind and its index. -/
inductive Target (a : exports.Addresses) (globals : List Global) (s : exports.Exported) : Nat → Nat → Prop
  | func : s.kind.val = 0 → s.value.val < 2^32 → Target a globals s 0 ((s.wrapper.map (·.val)).getD s.value.val)
  | data {index} : s.kind.val = 1 →
      Points a globals index (if s.tls then (s.value.val+(2^64-a.tls_base.val))%2^64 else s.value.val) → Target a globals s 3 index
  | global : s.kind.val = 2 → s.value.val < 2^32 → Target a globals s 3 s.value.val
  | tag : s.kind.val = 4 → s.value.val < 2^32 → Target a globals s 4 s.value.val
  | table : s.kind.val = 5 → s.value.val < 2^32 → Target a globals s 1 s.value.val

theorem Target.more {a globals s k i} (h : Target a globals s k i) (rest : List Global) : Target a (globals ++ rest) s k i := by
  cases h with
  | func k v => exact .func k v
  | data k p => exact .data k (p.more rest)
  | global k v => exact .global k v
  | tag k v => exact .tag k v
  | table k v => exact .table k v

theorem target_of {a globals s k i more} (h : Shows a globals s k i more) : Target a (globals ++ more) s k i := by
  cases h with
  | func k v => exact .func k v
  | data k p => exact .data k ⟨globals.length,_,rfl,by simp,p⟩
  | global k v => exact .global k v
  | tag k v => exact .tag k v
  | table k v => exact .table k v

/-- What a hash table has for a key: the latest insertion. -/
def found {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) : Option V := (m.find? (k = ·.1)).map (·.2)

/-- `row` exports symbol `e.2` as `e.1`. -/
def Exports (s : exports.Symbols) (globals : List Global) (e : String × Ref) (row : Row) : Prop :=
  row.1 = e.1 ∧ ∃ o y v, s.objects.val[e.2.1.val]? = some o ∧ o.symbols.val[e.2.2.val]? = some y ∧
    bald_wasm_values.values.SymbolValues.get s.values e.2 = ok (some v) ∧
    Target s.addresses globals ⟨y.kind,y.flags &&& 256#u32 != 0#u32,v,found s.wrapper_ids e.2⟩ row.2.1.val row.2.2.val

theorem Exports.more {s globals e row} (h : Exports s globals e row) (rest : List Global) : Exports s (globals ++ rest) e row := by
  obtain ⟨label,o,y,v,ho,hy,hv,is⟩ := h
  exact ⟨label,o,y,v,ho,hy,hv,is.more rest⟩

theorem at_slice {T : Type} {s : Slice T} {i : Std.Usize} {x : T} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y e
    cases same h
    simpa using e

theorem at_vec {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x) : v.val[i.val]? = some x := by
  exact at_slice h

theorem fold_found {K V : Type} [DecidableEq K] {same_ : K → K → Result Bool} (is : ∀ {a b c}, same_ a b = ok c → c = decide (a = b))
    {m : List (K × V)} {k : K} {o : Option V}
    (h : m.foldr (fun (l,v) rest => do let b ← same_ k l; if b then ok (some v) else rest) (ok none) = ok o) : o = found m k := by
  induction m generalizing o with
  | nil => cases same h; rfl
  | cons x m ih =>
    rw [List.foldr_cons] at h
    obtain ⟨b,eq,h⟩ := bind_ok.mp h
    cases is eq
    by_cases here : k = x.1
    · simp only [here,decide_true,ite_true] at h
      cases same h
      simp [found,here]
    · simp only [here,decide_false,Bool.false_eq_true,ite_false] at h
      rw [ih h]
      simp [found,here]

theorem wrapper_is {m : List (Ref × Std.U32)} {r : Ref} {o}
    (h : hashbrown_1.map.HashMap.get (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize)
      (Pair.Insts.CoreHashHash Usize.Insts.CoreHashHash Usize.Insts.CoreHashHash)
      foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
      allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
      (Pair.Insts.CoreHashHash Usize.Insts.CoreHashHash Usize.Insts.CoreHashHash)
      (equivalent.Equivalent.Blanket (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize)
        (core.borrow.Borrow.Blanket Ref)) m r = ok o) : o = found m r := by
  refine fold_found (fun {a b c} eq => ?_) h
  obtain ⟨_,go,eq⟩ := bind_ok.mp eq
  cases same go
  simp [core.tuple.PartialEqPair.eq] at eq
  split at eq <;> cases same eq <;> simp_all [Prod.ext_iff]

theorem next_nil {T : Type} {v : alloc.vec.into_iter.IntoIter T} (h : (show alloc.vec.Vec T from v).val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next v = ok (none,v) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i e
    cases h.symm.trans e

theorem next_cons {T : Type} {v : alloc.vec.into_iter.IntoIter T} {t : T} {ts}
    (h : (show alloc.vec.Vec T from v).val = t :: ts) :
    ∃ w, alloc.vec.into_iter.IteratorIntoIter.next v = ok (some t,w) ∧ (show alloc.vec.Vec T from w).val = ts := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i e
    cases h.symm.trans e
  · rename_i e
    cases h.symm.trans e
    exact ⟨_,rfl,by simp⟩

theorem slice_nil {T : Type} {i : core.slice.iter.Iter T} (h : i.slice.val.drop i.i = []) :
    ∃ j, core.slice.iter.IteratorSliceIter.next i = ok (none,j) := by
  have := core.iter.traits.iterator.Iterator.Yields.ofSlice i.slice i.i
  rw [h] at this
  cases this with
  | nil e => exact ⟨_,e⟩

theorem slice_cons {T : Type} {i : core.slice.iter.Iter T} {t ts} (h : i.slice.val.drop i.i = t :: ts) :
    ∃ j, core.slice.iter.IteratorSliceIter.next i = ok (some t,j) ∧ j.slice.val.drop j.i = ts := by
  have lt : i.i < i.slice.val.length := by
    have := congrArg List.length h
    simp at this
    omega
  rw [List.drop_eq_getElem_cons lt] at h
  cases h
  refine ⟨⟨i.slice,i.i+1⟩,?_,rfl⟩
  unfold core.slice.iter.IteratorSliceIter.next
  simp [lt]
  rfl

theorem each_exact {s : exports.Symbols} {es : alloc.vec.Vec (String × Ref)} {globals globals' : alloc.vec.Vec Global}
    {rows rows' : alloc.vec.Vec Row} (run : exports.Symbols.each s es globals rows = ok (.Ok (),globals',rows')) :
    ∃ more new, globals'.val = globals.val ++ more ∧ rows'.val = rows.val ++ new ∧
      List.Forall₂ (Exports s globals'.val) es.val new := by
  unfold exports.Symbols.each at run
  obtain ⟨i,go,run⟩ := bind_ok.mp run
  cases same go
  unfold exports.Symbols.each_loop at run
  refine walk (view := fun v : alloc.vec.into_iter.IntoIter (String × Ref) => v.val)
    (fun es (b : alloc.vec.Vec Global × alloc.vec.Vec Row)
      (x : core.result.Result Unit anyhow.Error × alloc.vec.Vec Global × alloc.vec.Vec Row) =>
      x.1 = .Ok () → ∃ more new, x.2.1.val = b.1.val ++ more ∧ x.2.2.val = b.2.val ++ new ∧
        List.Forall₂ (Exports s x.2.1.val) es new) ?_ ?_ _ _ _ _ rfl run rfl
  · rintro i ⟨g,r⟩ x here go
    unfold exports.Symbols.each_loop.body at go
    simp only at go
    rw [next_nil here] at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    cases same go
    exact ⟨_,rfl,fun _ => ⟨[],[],by simp,by simp,.nil⟩⟩
  · rintro i ⟨g,r⟩ x ⟨label,at_⟩ ts here go
    obtain ⟨j,next,left⟩ := next_cons here
    unfold exports.Symbols.each_loop.body at go
    simp only at go
    rw [next] at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    obtain ⟨i1,i2⟩ := at_
    obtain ⟨o,ho,go⟩ := bind_ok.mp go
    obtain ⟨y,hy,go⟩ := bind_ok.mp go
    obtain ⟨v,hv,go⟩ := bind_ok.mp go
    obtain ⟨r1,given,go⟩ := bind_ok.mp go
    cases same given
    cases v with
    | none =>
      obtain ⟨_,b,go⟩ := bind_ok.mp go
      cases same b
      obtain ⟨_,b,go⟩ := bind_ok.mp go
      obtain ⟨_,rfl⟩ := refused b
      cases same go
      exact .inl ⟨_,rfl,by simp⟩
    | some v =>
      obtain ⟨_,b,go⟩ := bind_ok.mp go
      cases same b
      obtain ⟨w,hw,go⟩ := bind_ok.mp go
      cases wrapper_is hw
      obtain ⟨w,copy,go⟩ := bind_ok.mp go
      obtain ⟨f,flag,go⟩ := bind_ok.mp go
      cases same flag
      obtain ⟨⟨r1,g1,rows1⟩,made,go⟩ := bind_ok.mp go
      cases r1 with
      | Err =>
        obtain ⟨_,b,go⟩ := bind_ok.mp go
        cases same b
        obtain ⟨_,b,go⟩ := bind_ok.mp go
        obtain ⟨_,rfl⟩ := refused b
        cases same go
        exact .inl ⟨_,rfl,by simp⟩
      | Ok =>
        obtain ⟨_,b,go⟩ := bind_ok.mp go
        cases same b
        cases same go
        refine .inr ⟨_,_,rfl,left,fun x rest ok_ => ?_⟩
        obtain ⟨more,new,globals_,rows_,each⟩ := rest ok_
        obtain ⟨kind,index,extra,row,grown,shows⟩ := symbol_exact made
        refine ⟨extra ++ more,(label,kind,index) :: new,by simp [globals_,grown],by simp [rows_,row],.cons ?_ each⟩
        have w_ : w = found s.wrapper_ids (i1,i2) := by
          cases h : found s.wrapper_ids (i1,i2) <;> rw [h] at copy <;> exact (same copy).symm
        subst w_
        rw [globals_,grown]
        exact ⟨rfl,o,y,v,at_slice ho,at_vec hy,hv,(target_of shows).more more⟩

#print axioms each_exact
end WasmExportList
