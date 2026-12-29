import WasmLinkValidSpec

/-! Code stays well typed if its indices are renumbered consistently. `Code.Moved C D` relates code that uses the
indices of `C` to the same code with those of `D`: a call goes to a function of the same type, and so on. Nothing here is
about linking, so `D` can have more than `C`, and in any order.

Type indices inside of value types are not renumbered, since no relocation can point there. So all types that the code spells out
have to be `flat`. The types that `ref.func` and `call_ref` make can differ. -/
namespace WasmLink
open CoreLink

/-- A type that does not mention others by number. -/
def ValType.flat : ValType → Bool
  | .ref _ heap => heap < 0
  | _ => true

@[simp] theorem flat_i32 : ValType.i32.flat = true := rfl
@[simp] theorem flat_i64 : ValType.i64.flat = true := rfl

def FuncType.flat (t : FuncType) : Bool := (t.params ++ t.results).all ValType.flat

theorem FuncType.flat_iff {t : FuncType} : t.flat = true ↔ t.params.all ValType.flat = true ∧ t.results.all ValType.flat = true := by
  simp only [flat, List.all_append, Bool.and_eq_true]

/-- A function type that means the same in every module. -/
def Context.flatAt (C : Context) (i : Nat) : Option FuncType := C.types[i]?.filter FuncType.flat

theorem Context.flatAt_some {C : Context} (h : C.flatAt i = some t) : C.types[i]? = some t ∧ t.flat = true := by
  simpa [flatAt, Option.filter_eq_some_iff] using h

/-- What `x` finds, `y` finds too, up to `R`. -/
def Carries (x : Option α) (y : Option β) (R : α → β → Prop) : Prop := ∀ a, x = some a → ∃ b, y = some b ∧ R a b

/-! ## Operands -/

/-- An operand of code that uses the indices of `C`, and one in its place with those of `D`. The second may be less certain. -/
inductive Ty.Moved (C D : Context) : Ty → Ty → Prop
  | bot : Ty.Moved C D t .bot
  | botRef : t.isRef → t ≠ .bot → Ty.Moved C D t .botRef
  | flat : v.flat → Ty.Moved C D (.val v) (.val v)
  | typed {a b : Nat} : C.flatAt a = some t → D.flatAt b = some t → Ty.Moved C D (.val (.ref n (a : Int))) (.val (.ref n (b : Int)))

inductive StackMoved (C D : Context) : List Ty → List Ty → Prop
  | nil : StackMoved C D [] []
  | cons : Ty.Moved C D a b → StackMoved C D as bs → StackMoved C D (a::as) (b::bs)

theorem StackMoved.append {C D} (h : StackMoved C D a b) (k : StackMoved C D c d) : StackMoved C D (a++c) (b++d) := by
  induction h with
  | nil => exact k
  | cons x _ ih => exact .cons x ih

theorem StackMoved.split {C D} : ∀ {a c s : List Ty}, StackMoved C D (a++c) s → ∃ b d, s = b++d ∧ StackMoved C D a b ∧ StackMoved C D c d
  | [], _, s, h => ⟨[], s, rfl, .nil, h⟩
  | _::_, _, _, .cons x h =>
    let ⟨b, d, e, k, l⟩ := split h
    ⟨_::b, d, by rw [e]; rfl, .cons x k, l⟩

theorem StackMoved.bots {C D} : ∀ s : List Ty, StackMoved C D s (s.map fun _ => .bot)
  | [] => .nil
  | _::s => .cons .bot (bots s)

theorem StackMoved.vals {C D} : ∀ {ts : List ValType}, ts.all ValType.flat = true → StackMoved C D (ts.map .val) (ts.map .val)
  | [], _ => .nil
  | t::ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact .cons (.flat h.1) (vals h.2)

theorem StackMoved.flat {C D} {ts : List ValType} (h : ts.all ValType.flat = true) : StackMoved C D (stack ts) (stack ts) := by
  rw [stack, ← List.map_reverse]
  exact .vals (by simpa using h)

/-! ## Subtypes -/

theorem sameValTypes_flat {same a b} : ∀ {s t : List ValType}, s.all ValType.flat = true → t.all ValType.flat = true →
    (sameValTypes same a b s t = true ↔ s = t)
  | [], [], _, _ => by simp [sameValTypes]
  | [], _::_, _, _ => by simp [sameValTypes]
  | _::_, [], _, _ => by simp [sameValTypes]
  | x::s, y::t, hs, ht => by
    simp only [List.all_cons, Bool.and_eq_true] at hs ht
    have ih := sameValTypes_flat (same := same) (a := a) (b := b) hs.2 ht.2
    simp only [sameValTypes, Bool.and_eq_true, beq_iff_eq] at ih
    simp only [sameValTypes, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq, List.cons.injEq,
      Nat.add_right_cancel_iff]
    cases x <;> cases y <;> simp_all only [reduceCtorEq, false_and, and_false, beq_iff_eq, true_and, ValType.ref.injEq, ← ih]
    case ref.ref =>
      simp only [ValType.flat, decide_eq_true_eq] at hs ht
      simp only [hs, decide_true, Bool.true_or, ite_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨l, h, r⟩; exact ⟨h, l, r⟩
      · rintro ⟨h, l, r⟩; exact ⟨l, h, r⟩
    all_goals simp

/-- Two flat types are the same only if they are equal. -/
theorem sameType_flat {C : Context} {a b s t} (ha : C.flatAt a = some s) (hb : C.flatAt b = some t) :
    sameType C.types C.types.size a b = true ↔ s = t := by
  obtain ⟨ha, fa⟩ := Context.flatAt_some ha
  obtain ⟨hb, fb⟩ := Context.flatAt_some hb
  obtain ⟨n, hn⟩ : ∃ n, C.types.size = n+1 := ⟨C.types.size-1, by have := (Array.getElem?_eq_some_iff.mp ha).1; omega⟩
  rw [FuncType.flat_iff] at fa fb
  rw [hn, sameType]
  simp only [ha, hb, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, sameValTypes_flat fa.1 fb.1, sameValTypes_flat fa.2 fb.2]
  constructor
  · rintro (rfl | ⟨h, k⟩)
    · exact Option.some.inj (ha.symm.trans hb)
    · cases s; cases t; simp_all
  · rintro rfl
    exact .inr ⟨rfl, rfl⟩

theorem ValType.fits_flat {C D : Context} : ∀ {a b : ValType}, a.flat = true → b.flat = true → a.fits C b = a.fits D b
  | .ref .., .ref .., ha, hb => by
    simp only [flat, decide_eq_true_eq] at ha hb
    simp [fits, heapFits, ha, hb]
  | .ref .., .i32, _, _ | .ref .., .i64, _, _ | .ref .., .f32, _, _ | .ref .., .f64, _, _ | .ref .., .v128, _, _ => rfl
  | .i32, .ref .., _, _ | .i64, .ref .., _, _ | .f32, .ref .., _, _ | .f64, .ref .., _, _ | .v128, .ref .., _, _ => rfl
  | .i32, .i32, _, _ | .i32, .i64, _, _ | .i32, .f32, _, _ | .i32, .f64, _, _ | .i32, .v128, _, _ => rfl
  | .i64, .i32, _, _ | .i64, .i64, _, _ | .i64, .f32, _, _ | .i64, .f64, _, _ | .i64, .v128, _, _ => rfl
  | .f32, .i32, _, _ | .f32, .i64, _, _ | .f32, .f32, _, _ | .f32, .f64, _, _ | .f32, .v128, _, _ => rfl
  | .f64, .i32, _, _ | .f64, .i64, _, _ | .f64, .f32, _, _ | .f64, .f64, _, _ | .f64, .v128, _, _ => rfl
  | .v128, .i32, _, _ | .v128, .i64, _, _ | .v128, .f32, _, _ | .v128, .f64, _, _ | .v128, .v128, _, _ => rfl

theorem Ty.Moved.fits {C D} {a b : Ty} {t : ValType} (h : Ty.Moved C D a b) (ft : t.flat = true) (k : a.fits C t = true) :
    b.fits D t = true := by
  cases h with
  | bot => rfl
  | botRef r n =>
    cases a with
    | bot => exact absurd rfl n
    | botRef => exact k
    | val v =>
      cases v <;> simp [Ty.isRef, ValType.isRef] at r
      cases t <;> simp_all [Ty.fits, ValType.fits, ValType.isRef]
  | flat fv => simpa only [Ty.fits, ValType.fits_flat (D := D) fv ft] using k
  | typed =>
    cases t with
    | ref n y =>
      simp only [ValType.flat, decide_eq_true_eq] at ft
      simp only [Ty.fits, ValType.fits, heapFits, ft, Bool.and_eq_true] at k ⊢
      refine ⟨k.1, ?_⟩
      simpa [show ∀ n : Nat, ¬ (n : Int) < 0 by omega] using k.2
    | _ => simp [Ty.fits, ValType.fits] at k

/-- An operand that is to be a reference to a function of type `t`. -/
theorem Ty.Moved.fits_typed {C D} {a b : Ty} {x y : Nat} (h : Ty.Moved C D a b) (hx : C.flatAt x = some t) (hy : D.flatAt y = some t)
    (k : a.fits C (.ref true x) = true) : b.fits D (.ref true y) = true := by
  cases h with
  | bot => rfl
  | botRef => rfl
  | @flat v fv =>
    cases v with
    | ref n h =>
      simp only [ValType.flat, decide_eq_true_eq] at fv
      simpa [Ty.fits, ValType.fits, heapFits, fv, show ¬ (x : Int) < 0 by omega, show ¬ (y : Int) < 0 by omega] using k
    | _ => simp [Ty.fits, ValType.fits] at k
  | @typed _ _ i j hi hj =>
    simp only [Ty.fits, ValType.fits, heapFits, show ¬ (x : Int) < 0 by omega, show ¬ (i : Int) < 0 by omega, ite_false, Int.toNat_natCast, sameType_flat hi hx, Bool.and_eq_true] at k
    obtain ⟨_, rfl⟩ := k
    simp [Ty.fits, ValType.fits, heapFits, show ¬ (y : Int) < 0 by omega, show ¬ (j : Int) < 0 by omega, (sameType_flat hj hy).mpr rfl]

theorem StackMoved.allFit {C D} : ∀ {s s' : List Ty} {ts : List ValType}, StackMoved C D s s' → ts.all ValType.flat = true →
    allFit C s ts = true → allFit D s' ts = true
  | _, _, [], .nil, _, _ => rfl
  | _, _, _::_, .nil, _, k => by simp [WasmLink.allFit] at k
  | _, _, [], .cons _ _, _, k => by simp [WasmLink.allFit] at k
  | _, _, t::ts, .cons x h, f, k => by
    simp only [WasmLink.allFit, Bool.and_eq_true, List.all_cons] at k f ⊢
    exact ⟨x.fits f.1 k.1, allFit h f.2 k.2⟩

theorem StackMoved.allFit_rev {C D} {s s' : List Ty} {ts : List ValType} (h : StackMoved C D s s') (f : ts.all ValType.flat = true)
    (k : WasmLink.allFit C s ts.reverse = true) : WasmLink.allFit D s' ts.reverse = true := h.allFit (by simpa using f) k

theorem allFit_flat {C D : Context} {ts us : List ValType} (ht : ts.all ValType.flat = true) (hu : us.all ValType.flat = true)
    (k : allFit C (ts.map .val) us = true) : allFit D (ts.map .val) us = true := (StackMoved.vals ht).allFit hu k

theorem Ty.Moved.isRef {C D a b} (h : Ty.Moved C D a b) (k : a.isRef = true) : b.isRef = true := by
  cases h <;> first | rfl | exact k

theorem Ty.Moved.nonNull {C D a b} (h : Ty.Moved C D a b) (k : a.isRef = true) : Ty.Moved C D a.nonNull b.nonNull := by
  cases h with
  | bot =>
    cases a with
    | val v => cases v <;> simp [Ty.isRef, ValType.isRef] at k; exact .botRef rfl (by simp [Ty.nonNull])
    | _ => exact .botRef rfl (by simp [Ty.nonNull])
  | botRef r n =>
    cases a with
    | bot => exact absurd rfl n
    | botRef => exact .botRef rfl n
    | val v => cases v <;> simp [Ty.isRef, ValType.isRef] at k; exact .botRef rfl (by simp [Ty.nonNull])
  | @flat v fv =>
    cases v <;> simp [Ty.isRef, ValType.isRef] at k
    exact .flat (by simpa [ValType.flat] using fv)
  | typed ha hb => exact .typed ha hb

/-! ## Instructions -/

/-- Tables that code can use alike. -/
def TableType.Alike (s t : TableType) : Prop := s.element.flat = true ∧ t.element = s.element ∧ t.limits.wide = s.limits.wide

def Limits.Alike (l m : Limits) : Prop := m.wide = l.wide

/-- Instructions that use no index, or one of a local or a label. Their types do not depend on that. -/
def Op.Free : Op → Prop
  | .drop | .select | .unreachable | .br _ | .brIf _ | .brTable _ _ | .ret | .throwRef | .rethrow _ | .localGet _ | .localSet _
  | .localTee _ | .refIsNull | .refAsNonNull | .brOnNull _ | .brOnNonNull _ => True
  | _ => False

/-- `Op.Moved C D x y`: `y` does with the indices of `D` what `x` does with those of `C`. -/
inductive Op.Moved (C D : Context) : Op → Op → Prop
  | plain : ins.all ValType.flat = true → outs.all ValType.flat = true → Op.Moved C D (.plain ins outs) (.plain ins outs)
  | const : t.flat = true → Op.Moved C D (.const t) (.const t)
  | arith : t.flat = true → Op.Moved C D (.arith t) (.arith t)
  | selectAs : ts.all ValType.flat = true → Op.Moved C D (.selectAs ts) (.selectAs ts)
  | refNull : h < 0 → Op.Moved C D (.refNull h) (.refNull h)
  | same : op.Free → Op.Moved C D op op
  | access : ins.all ValType.flat = true → outs.all ValType.flat = true →
      Carries C.memories[a.memory]? D.memories[b.memory]? (fun l m => l.Alike m ∧ (l.wide = false → a.offset < 2^32 → b.offset < 2^32)) →
      b.align = a.align → Op.Moved C D (.access ins outs natural atomic a) (.access ins outs natural atomic b)
  | call : Carries (C.funcType f) (D.funcType g) (fun t u => t.flat = true ∧ u = t) → Op.Moved C D (.call f) (.call g)
  | returnCall : Carries (C.funcType f) (D.funcType g) (fun t u => t.flat = true ∧ u = t) → Op.Moved C D (.returnCall f) (.returnCall g)
  | callIndirect : C.flatAt a = some t → D.flatAt b = some t → Carries C.tables[i]? D.tables[j]? TableType.Alike →
      Op.Moved C D (.callIndirect a i) (.callIndirect b j)
  | returnCallIndirect : C.flatAt a = some t → D.flatAt b = some t → Carries C.tables[i]? D.tables[j]? TableType.Alike →
      Op.Moved C D (.returnCallIndirect a i) (.returnCallIndirect b j)
  | callRef : C.flatAt a = some t → D.flatAt b = some t → Op.Moved C D (.callRef a) (.callRef b)
  | returnCallRef : C.flatAt a = some t → D.flatAt b = some t → Op.Moved C D (.returnCallRef a) (.returnCallRef b)
  | throw : Carries (C.tagType x) (D.tagType y) (fun t u => t.flat = true ∧ u = t) → Op.Moved C D (.throw x) (.throw y)
  | globalGet : Carries C.globals[i]? D.globals[j]? (fun g h => g.type.flat = true ∧ h.type = g.type) → Op.Moved C D (.globalGet i) (.globalGet j)
  | globalSet : Carries C.globals[i]? D.globals[j]? (fun g h => g.type.flat = true ∧ h.type = g.type ∧ (g.mutable = true → h.mutable = true)) →
      Op.Moved C D (.globalSet i) (.globalSet j)
  | tableGet : Carries C.tables[i]? D.tables[j]? TableType.Alike → Op.Moved C D (.tableGet i) (.tableGet j)
  | tableSet : Carries C.tables[i]? D.tables[j]? TableType.Alike → Op.Moved C D (.tableSet i) (.tableSet j)
  | tableSize : Carries C.tables[i]? D.tables[j]? TableType.Alike → Op.Moved C D (.tableSize i) (.tableSize j)
  | tableGrow : Carries C.tables[i]? D.tables[j]? TableType.Alike → Op.Moved C D (.tableGrow i) (.tableGrow j)
  | tableFill : Carries C.tables[i]? D.tables[j]? TableType.Alike → Op.Moved C D (.tableFill i) (.tableFill j)
  | tableCopy : Carries C.tables[i]? D.tables[j]? TableType.Alike → Carries C.tables[k]? D.tables[l]? TableType.Alike →
      Op.Moved C D (.tableCopy i k) (.tableCopy j l)
  | memorySize : Carries C.memories[i]? D.memories[j]? Limits.Alike → Op.Moved C D (.memorySize i) (.memorySize j)
  | memoryGrow : Carries C.memories[i]? D.memories[j]? Limits.Alike → Op.Moved C D (.memoryGrow i) (.memoryGrow j)
  | memoryFill : Carries C.memories[i]? D.memories[j]? Limits.Alike → Op.Moved C D (.memoryFill i) (.memoryFill j)
  | memoryCopy : Carries C.memories[i]? D.memories[j]? Limits.Alike → Carries C.memories[k]? D.memories[l]? Limits.Alike →
      Op.Moved C D (.memoryCopy i k) (.memoryCopy j l)
  /-- Something outside of the code has to name a function that `ref.func` uses. -/
  | refFunc : Carries C.funcs[f]? D.funcs[g]? (fun a b => ∃ t, C.flatAt a = some t ∧ D.flatAt b = some t) → D.declared[g]? = some true →
      Op.Moved C D (.refFunc f) (.refFunc g)

/-- What stands around the code is the same: its locals, its labels and its results. -/
structure Around (C D : Context) : Prop where
  locals : D.locals = C.locals
  labels : D.labels = C.labels
  results : D.results = C.results
  flatLocals : ∀ t ∈ C.locals, t.flat = true
  flatLabels : ∀ l ∈ C.labels, l.types.all ValType.flat = true
  flatResults : C.results.all ValType.flat = true

theorem Around.enter {C D} (h : Around C D) (f : ts.all ValType.flat = true) : Around (C.enter ts handler) (D.enter ts handler) where
  locals := h.locals
  labels := by simp [Context.enter, h.labels]
  results := h.results
  flatLocals := h.flatLocals
  flatLabels := by
    intro l m
    rcases List.mem_cons.mp m with rfl | m
    · exact f
    · exact h.flatLabels l m
  flatResults := h.flatResults

theorem Around.label {C D} (h : Around C D) {l : Nat} {g : Label} (k : C.labels[l]? = some g) :
    D.labels[l]? = some g ∧ g.types.all ValType.flat = true :=
  ⟨by rw [h.labels, k], h.flatLabels g (List.mem_of_getElem? k)⟩

theorem Around.local_ {C D} (h : Around C D) {i : Nat} {t : ValType} (k : C.locals[i]? = some t) :
    D.locals[i]? = some t ∧ t.flat = true :=
  ⟨by rw [h.locals, k], h.flatLocals t (Array.mem_of_getElem? k)⟩

theorem flat_address (l : Limits) : l.address.flat = true := by unfold Limits.address; split <;> rfl
theorem flat_shorter (l m : Limits) : (shorter l m).flat = true := by unfold shorter; split <;> rfl
theorem Limits.Alike.address {l m : Limits} (h : l.Alike m) : m.address = l.address := by simp only [Limits.address, show m.wide = l.wide from h]

/-- The operands and results of an instruction, once with the indices of each context. -/
structure SigMoved (C D : Context) (x y : Sig) : Prop where
  takes : ∀ s s', StackMoved C D s s' → allFit C s x.1.reverse = true → allFit D s' y.1.reverse = true
  gives : StackMoved C D (stack x.2) (stack y.2)

theorem SigMoved.flat {C D ins outs} (h : ins.all ValType.flat = true) (k : outs.all ValType.flat = true) : SigMoved C D (ins, outs) (ins, outs) :=
  ⟨fun _ _ m f => m.allFit_rev h f, .flat k⟩

/-- With a reference to a function on top. -/
theorem StackMoved.takes_typed {C D} {s s' : List Ty} {ps : List ValType} {a b : Nat} (hp : ps.all ValType.flat = true)
    (ha : C.flatAt a = some t) (hb : D.flatAt b = some t) (m : StackMoved C D s s')
    (f : WasmLink.allFit C s (ps ++ [ValType.ref true a]).reverse = true) : WasmLink.allFit D s' (ps ++ [ValType.ref true b]).reverse = true := by
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at f ⊢
  cases m with
  | nil => simp [WasmLink.allFit] at f
  | cons x m =>
    simp only [WasmLink.allFit, Bool.and_eq_true] at f ⊢
    exact ⟨x.fits_typed ha hb f.1, m.allFit_rev hp f.2⟩

theorem Context.callee_moved {C D : Context} (ha : C.flatAt a = some t) (hb : D.flatAt b = some t)
    (h : Carries C.tables[i]? D.tables[j]? TableType.Alike) (k : C.callee a i = some x) : D.callee b j = some x ∧ x.1 = t ∧ x.2.flat = true := by
  obtain ⟨ha, _⟩ := Context.flatAt_some ha
  obtain ⟨hb, _⟩ := Context.flatAt_some hb
  simp only [callee, Option.bind_eq_bind, Option.bind_eq_some_iff, ha, hb, when, Option.pure_def, Option.some.injEq] at k ⊢
  obtain ⟨u, hu, _, fit, _, rfl, rfl⟩ := k
  obtain ⟨v, hv, fu, e, w⟩ := h u hu
  refine ⟨⟨v, hv, (), ?_, _, rfl, ?_⟩, rfl, flat_address _⟩
  · rw [e, ← ValType.fits_flat (C := C) fu rfl]; exact fit
  · rw [Limits.Alike.address w]

theorem signature_moved {C D : Context} (around : Around C D) {x y : Op} (h : x.Moved C D y) {sig : Sig} (k : signature C known x = some sig) :
    ∃ sig', signature D known y = some sig' ∧ SigMoved C D sig sig' := by
  cases h with
  | plain hi ho => cases k; exact ⟨_, rfl, .flat hi ho⟩
  | const f => cases k; exact ⟨_, rfl, .flat rfl (by simpa using f)⟩
  | arith f => cases k; exact ⟨_, rfl, .flat (by simpa using f) (by simpa using f)⟩
  | selectAs f =>
    rename_i ts
    match ts, f, k with
    | [t], f, k =>
      simp only [List.all_cons, List.all_nil, Bool.and_true] at f
      simp only [signature, when, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
      obtain ⟨_, _, rfl⟩ := k
      refine ⟨_, ⟨(), ?_, rfl⟩, .flat (by simp [f]) (by simpa using f)⟩
      have : t.within D.types.size = true := by
        cases t <;> simp_all [ValType.within, ValType.flat]
        omega
      simp [this]
  | refNull hh =>
    simp only [signature, when, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
    obtain ⟨_, _, rfl⟩ := k
    exact ⟨_, ⟨(), by rw [ite_eq_left]; simp; omega, rfl⟩, .flat rfl (by simp [ValType.flat, hh])⟩
  | same m =>
    cases x <;> simp only [Op.Free] at m <;> try simp only [signature, reduceCtorEq] at k
    case brIf =>
      simp only [signature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
      obtain ⟨g, hg, rfl⟩ := k
      obtain ⟨hd, f⟩ := around.label hg
      exact ⟨_, ⟨g, hd, rfl⟩, .flat (by simpa using f) f⟩
    case localGet =>
      simp only [signature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
      obtain ⟨t, ht, _, w, rfl⟩ := k
      obtain ⟨hd, f⟩ := around.local_ ht
      exact ⟨_, ⟨t, hd, (), w, rfl⟩, .flat rfl (by simpa using f)⟩
    case localSet =>
      simp only [signature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
      obtain ⟨t, ht, rfl⟩ := k
      obtain ⟨hd, f⟩ := around.local_ ht
      exact ⟨_, ⟨t, hd, rfl⟩, .flat (by simpa using f) rfl⟩
    case localTee =>
      simp only [signature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
      obtain ⟨t, ht, rfl⟩ := k
      obtain ⟨hd, f⟩ := around.local_ ht
      exact ⟨_, ⟨t, hd, rfl⟩, .flat (by simpa using f) (by simpa using f)⟩
  | access hi ho m al =>
    simp only [signature, when, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
    obtain ⟨l, hl, _, h1, _, h2, rfl⟩ := k
    obtain ⟨l', hl', w, off⟩ := m l hl
    refine ⟨_, ⟨l', hl', (), by rw [al]; exact h1, (), ?_, rfl⟩, ?_⟩
    · split at h2
      · rename_i t
        rw [ite_eq_left]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at t ⊢
        rw [show l'.wide = l.wide from w]
        cases hw : l.wide with
        | true => exact .inl rfl
        | false => rw [hw] at t; exact .inr (off hw (by simpa using t))
      · cases h2
    · rw [Limits.Alike.address w]
      exact .flat (by simpa [flat_address] using hi) ho
  | call c =>
    simp only [signature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
    obtain ⟨t, ht, rfl⟩ := k
    obtain ⟨_, hu, f, rfl⟩ := c t ht
    have f := FuncType.flat_iff.mp f
    exact ⟨_, ⟨_, hu, rfl⟩, .flat f.1 f.2⟩
  | callIndirect ha hb ht =>
    simp only [signature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists] at k ⊢
    obtain ⟨t, ad, hc, rfl⟩ := k
    obtain ⟨hd, rfl, f⟩ := Context.callee_moved ha hb ht hc
    have g := FuncType.flat_iff.mp (Context.flatAt_some ha).2
    exact ⟨_, _, ⟨_, _, hd, rfl⟩, .flat (by simp only [List.all_append, g.1]; simpa using f) g.2⟩
  | callRef ha hb =>
    obtain ⟨ha', f⟩ := Context.flatAt_some ha
    obtain ⟨hb', _⟩ := Context.flatAt_some hb
    have f := FuncType.flat_iff.mp f
    simp only [signature, ha', hb', Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at k ⊢
    subst k
    exact ⟨_, rfl, fun s s' m g => m.takes_typed f.1 ha hb g, .flat f.2⟩
  | globalGet c =>
    simp only [signature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
    obtain ⟨g, hg, rfl⟩ := k
    obtain ⟨g', hg', f, e⟩ := c g hg
    exact ⟨_, ⟨g', hg', rfl⟩, by rw [e]; exact .flat rfl (by simpa using f)⟩
  | globalSet c =>
    simp only [signature, when, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
    obtain ⟨g, hg, _, m, rfl⟩ := k
    obtain ⟨g', hg', f, e, w⟩ := c g hg
    refine ⟨_, ⟨g', hg', (), ?_, rfl⟩, by rw [e]; exact .flat (by simpa using f) rfl⟩
    split at m
    · rw [ite_eq_left (w ‹_›)]
    · cases m
  | tableGet c | tableSet c | tableSize c | tableGrow c | tableFill c =>
    simp only [signature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
    obtain ⟨t, ht, rfl⟩ := k
    obtain ⟨t', ht', f, e, w⟩ := c t ht
    refine ⟨_, ⟨t', ht', rfl⟩, ?_⟩
    rw [Limits.Alike.address w]
    try rw [e]
    exact .flat (by simp [f, flat_address]) (by simp [f, flat_address])
  | tableCopy c d =>
    simp only [signature, when, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
    obtain ⟨t, ht, u, hu, _, m, rfl⟩ := k
    obtain ⟨t', ht', ft, et, wt⟩ := c t ht
    obtain ⟨u', hu', fu, eu, wu⟩ := d u hu
    refine ⟨_, ⟨t', ht', u', hu', (), ?_, rfl⟩, ?_⟩
    · rw [et, eu, ← ValType.fits_flat (C := C) fu ft]; exact m
    · rw [Limits.Alike.address wt, Limits.Alike.address wu]
      simp only [shorter, wt, wu]
      exact .flat (by simp only [List.all_cons, flat_address]; split <;> rfl) rfl
  | memorySize c | memoryGrow c | memoryFill c =>
    simp only [signature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
    obtain ⟨t, ht, rfl⟩ := k
    obtain ⟨t', ht', w⟩ := c t ht
    refine ⟨_, ⟨t', ht', rfl⟩, ?_⟩
    rw [Limits.Alike.address w]
    exact .flat (by simp [flat_address]) (by simp [flat_address])
  | memoryCopy c d =>
    simp only [signature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
    obtain ⟨t, ht, u, hu, rfl⟩ := k
    obtain ⟨t', ht', wt⟩ := c t ht
    obtain ⟨u', hu', wu⟩ := d u hu
    refine ⟨_, ⟨t', ht', u', hu', rfl⟩, ?_⟩
    rw [Limits.Alike.address wt, Limits.Alike.address wu]
    simp only [shorter, show t'.wide = t.wide from wt, show u'.wide = u.wide from wu]
    exact .flat (by simp only [List.all_cons, flat_address]; split <;> rfl) rfl
  | refFunc c d =>
    simp only [signature, when, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
    obtain ⟨_, _, a, ha, rfl⟩ := k
    obtain ⟨b, hb, t, ta, tb⟩ := c a ha
    exact ⟨_, ⟨(), by simp [d], b, hb, rfl⟩, fun s s' m f => by cases m <;> simp_all [allFit], .cons (.typed ta tb) .nil⟩
  | _ => simp [signature] at k

/-! ## Effects -/

theorem effect_moved {C D : Context} (around : Around C D) {x y : Op} (h : x.Moved C D y) {s s' outs : List Ty}
    (m : StackMoved C D s s') (e : Effect C known x s outs) : ∃ outs', Effect D known y s' outs' ∧ StackMoved C D outs outs' := by
  cases e with
  | fixed sig fit =>
    obtain ⟨_, k, takes, gives⟩ := signature_moved around h sig
    exact ⟨_, .fixed k (takes _ _ m fit), gives⟩
  | drop =>
    cases h
    match m with | .cons _ .nil => exact ⟨_, .drop, .nil⟩
  | select hc hp ha hb =>
    cases h
    match m with
    | .cons c (.cons b (.cons a .nil)) =>
      rename_i t _ _ _ _ _ _
      have self : ∀ {x x'}, x = .bot ∨ x = t → Ty.Moved C D x x' → x' = .bot ∨ x' = t := by
        intro x x' hx hm
        cases hm with
        | bot => exact .inl rfl
        | botRef r n =>
          rcases hx with rfl | rfl
          · exact absurd rfl n
          · cases x with
            | bot => exact absurd rfl n
            | botRef => cases hp
            | val v => simp_all [Ty.isRef, Ty.isPlain]
        | flat => exact hx
        | typed =>
          rcases hx with h | rfl
          · cases h
          · simp [Ty.isPlain, ValType.isRef] at hp
      refine ⟨[t], .select (c.fits rfl hc) hp (self ha a) (self hb b), .cons ?_ .nil⟩
      cases t with
      | bot => exact .bot
      | botRef => cases hp
      | val v => cases v <;> first | exact .flat rfl | simp [Ty.isPlain, ValType.isRef] at hp
  | isNull r =>
    cases h
    match m with | .cons a .nil => exact ⟨_, .isNull (a.isRef r), .cons (.flat rfl) .nil⟩
  | asNonNull r =>
    cases h
    match m with | .cons a .nil => exact ⟨_, .asNonNull (a.isRef r), .cons (a.nonNull r) .nil⟩
  | brOnNull r hl fit =>
    cases h
    obtain ⟨hd, f⟩ := around.label hl
    match m with | .cons a m => exact ⟨_, .brOnNull (a.isRef r) hd (m.allFit_rev f fit), .cons (a.nonNull r) (.flat f)⟩
  | brOnNonNull r hl split top last fit =>
    cases h
    obtain ⟨hd, f⟩ := around.label hl
    have f : _ = true := (List.all_reverse (l := _)).symm ▸ f
    rw [split] at f
    simp only [List.all_cons, Bool.and_eq_true] at f
    match m with | .cons a m => exact ⟨_, .brOnNonNull (a.isRef r) hd split ((a.nonNull r).fits f.1 top) last (m.allFit f.2 fit), .vals f.2⟩

theorem final_moved {C D : Context} (around : Around C D) {x y : Op} (h : x.Moved C D y) {s s' : List Ty}
    (m : StackMoved C D s s') (e : Final C x s) : Final D y s' := by
  cases e with
  | brTable hc hl =>
    cases h
    match m with
    | .cons c m =>
      refine .brTable (c.fits rfl hc) fun l mem => ?_
      obtain ⟨g, hg, fit⟩ := hl l mem
      obtain ⟨hd, f⟩ := around.label hg
      exact ⟨g, hd, m.allFit_rev f fit⟩
  | fixed sig fit =>
    cases h with
    | same k =>
      cases x <;> simp only [Op.Free] at k <;> try simp only [finalSignature, reduceCtorEq] at sig
      case unreachable => cases sig; exact .fixed rfl (m.allFit_rev rfl fit)
      case br =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at sig
        obtain ⟨g, hg, rfl⟩ := sig
        obtain ⟨hd, f⟩ := around.label hg
        exact .fixed (by simp only [finalSignature, hd]; rfl) (m.allFit_rev f fit)
      case ret => cases sig; exact .fixed (by simp only [finalSignature, around.results]) (m.allFit_rev around.flatResults fit)
      case throwRef => cases sig; exact .fixed rfl (m.allFit_rev rfl fit)
      case rethrow =>
        exact .fixed (by simp only [finalSignature, around.labels]; exact sig) (m.allFit_rev (by
          simp only [when, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at sig
          obtain ⟨_, _, _, _, rfl⟩ := sig
          rfl) fit)
    | returnCall c =>
      simp only [finalSignature, when, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at sig
      obtain ⟨t, ht, _, r, rfl⟩ := sig
      obtain ⟨_, hu, f, rfl⟩ := c t ht
      have f := FuncType.flat_iff.mp f
      split at r
      · refine .fixed ?_ (m.allFit_rev f.1 fit)
        simp [finalSignature, hu, when, around.results, allFit_flat (D := D) f.2 around.flatResults ‹_›]
      · cases r
    | returnCallIndirect ha hb ht =>
      simp only [finalSignature, when, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists] at sig
      obtain ⟨t, ad, hc, _, r, rfl⟩ := sig
      obtain ⟨hd, rfl, g⟩ := Context.callee_moved ha hb ht hc
      have f := FuncType.flat_iff.mp (Context.flatAt_some ha).2
      split at r
      · refine .fixed (ins := t.params ++ [ad]) ?_ (m.allFit_rev (by simp only [List.all_append, f.1]; simpa using g) fit)
        simp [finalSignature, hd, when, around.results, allFit_flat (D := D) f.2 around.flatResults ‹_›]
      · cases r
    | returnCallRef ha hb =>
      obtain ⟨ha', f⟩ := Context.flatAt_some ha
      obtain ⟨hb', _⟩ := Context.flatAt_some hb
      have f := FuncType.flat_iff.mp f
      simp only [finalSignature, when, ha', Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at sig
      obtain ⟨_, r, rfl⟩ := sig
      split at r
      · refine .fixed ?_ (m.takes_typed f.1 ha hb fit)
        simp [finalSignature, hb', when, around.results, allFit_flat (D := D) f.2 around.flatResults ‹_›]
      · cases r
    | throw c =>
      simp only [finalSignature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at sig
      obtain ⟨t, ht, rfl⟩ := sig
      obtain ⟨_, hu, f, rfl⟩ := c t ht
      exact .fixed (by simp only [finalSignature, hu]; rfl) (m.allFit_rev (FuncType.flat_iff.mp f).1 fit)
    | _ => simp [finalSignature] at sig

theorem nowKnown_moved {C D : Context} (around : Around C D) {x y : Op} (h : x.Moved C D y) : nowKnown D known y = nowKnown C known x := by
  cases h <;> first | rfl | (cases x <;> simp only [nowKnown, around.locals])

/-! ## Code -/

/-- The parts of a context that relocations are about. -/
def Context.base (C : Context) : Context := {C with locals := #[], labels := [], results := []}

inductive BlockType.Moved (C D : Context) : BlockType → BlockType → Prop
  | empty : BlockType.Moved C D .empty .empty
  | result : t.flat = true → BlockType.Moved C D (.result t) (.result t)
  | type : C.flatAt a = some t → D.flatAt b = some t → BlockType.Moved C D (.type a) (.type b)

/-- What a clause for one of these tags finds. No tag means all of them. -/
def TagMoved (C D : Context) (x y : Option Nat) : Prop := match x, y with
  | none, none => True
  | some a, some b => Carries (C.tagType a) (D.tagType b) fun t u => t.flat = true ∧ u = t
  | _, _ => False

theorem TagMoved.type {C D : Context} (h : TagMoved C.base D.base (some a) (some b)) (k : C.tagType a = some t) :
    D.tagType b = some t ∧ t.flat = true := by
  have h : Carries (C.tagType a) (D.tagType b) fun t u => t.flat = true ∧ u = t := h
  obtain ⟨u, hu, f, e⟩ := h t k
  exact ⟨by rw [hu, e], f⟩

structure Catch.Moved (C D : Context) (c d : Catch) : Prop where
  tag : TagMoved C D c.tag d.tag
  ref : d.ref = c.ref
  label : d.label = c.label

inductive CatchesMoved (C D : Context) : List Catch → List Catch → Prop
  | nil : CatchesMoved C D [] []
  | cons : c.Moved C D d → CatchesMoved C D cs ds → CatchesMoved C D (c::cs) (d::ds)

mutual

inductive Code.Moved (C D : Context) : Code → Code → Prop
  | nil : Code.Moved C D .nil .nil
  | op : x.Moved C D y → Code.Moved C D c d → Code.Moved C D (.op x c) (.op y d)
  | block : t.Moved C D u → Code.Moved C D a b → Code.Moved C D c d → Code.Moved C D (.block t a c) (.block u b d)
  | loop : t.Moved C D u → Code.Moved C D a b → Code.Moved C D c d → Code.Moved C D (.loop t a c) (.loop u b d)
  | cond : t.Moved C D u → Code.Moved C D a b → Code.Moved C D e f → Code.Moved C D c d → Code.Moved C D (.cond t a e c) (.cond u b f d)
  | tryTable : t.Moved C D u → CatchesMoved C D cs ds → Code.Moved C D a b → Code.Moved C D c d →
      Code.Moved C D (.tryTable t cs a c) (.tryTable u ds b d)
  | tryCatch : t.Moved C D u → Code.Moved C D a b → Handlers.Moved C D hs is → Code.Moved C D c d →
      Code.Moved C D (.tryCatch t a hs c) (.tryCatch u b is d)
  | tryDelegate : t.Moved C D u → Code.Moved C D a b → Code.Moved C D c d → Code.Moved C D (.tryDelegate t a l c) (.tryDelegate u b l d)

inductive Handlers.Moved (C D : Context) : Handlers → Handlers → Prop
  | nil : Handlers.Moved C D .nil .nil
  | on : TagMoved C D x y → Code.Moved C D a b → Handlers.Moved C D hs is → Handlers.Moved C D (.on x a hs) (.on y b is)

end

theorem StackMoved.base {C D : Context} : ∀ {s s'}, StackMoved C.base D.base s s' → StackMoved C D s s'
  | _, _, .nil => .nil
  | _, _, .cons x h => .cons (match x with | .bot => .bot | .botRef a b => .botRef a b | .flat a => .flat a | .typed a b => .typed a b) h.base

theorem Op.Moved.unbase {C D : Context} {x y : Op} (h : x.Moved C.base D.base y) : x.Moved C D y := by
  cases h with
  | plain a b => exact .plain a b
  | const a => exact .const a
  | arith a => exact .arith a
  | selectAs a => exact .selectAs a
  | refNull a => exact .refNull a
  | same a => exact .same a
  | access a b c d => exact .access a b c d
  | call a => exact .call a
  | returnCall a => exact .returnCall a
  | callIndirect a b c => exact .callIndirect a b c
  | returnCallIndirect a b c => exact .returnCallIndirect a b c
  | callRef a b => exact .callRef a b
  | returnCallRef a b => exact .returnCallRef a b
  | throw a => exact .throw a
  | globalGet a => exact .globalGet a
  | globalSet a => exact .globalSet a
  | tableGet a => exact .tableGet a
  | tableSet a => exact .tableSet a
  | tableSize a => exact .tableSize a
  | tableGrow a => exact .tableGrow a
  | tableFill a => exact .tableFill a
  | tableCopy a b => exact .tableCopy a b
  | memorySize a => exact .memorySize a
  | memoryGrow a => exact .memoryGrow a
  | memoryFill a => exact .memoryFill a
  | memoryCopy a b => exact .memoryCopy a b
  | refFunc a b => exact .refFunc a b

theorem blockSig_moved {C D : Context} {t u : BlockType} (h : t.Moved C.base D.base u) (k : blockSig C t = some (ps, rs)) :
    blockSig D u = some (ps, rs) ∧ ps.all ValType.flat = true ∧ rs.all ValType.flat = true := by
  cases h with
  | empty => cases k; exact ⟨rfl, rfl, rfl⟩
  | @result t f =>
    simp only [blockSig, when, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k ⊢
    obtain ⟨_, _, rfl, rfl⟩ := k
    refine ⟨⟨(), ?_, rfl, rfl⟩, rfl, by simpa using f⟩
    have : t.within D.types.size = true := by
      cases t <;> simp_all [ValType.within, ValType.flat]
      omega
    simp [this]
  | type ha hb =>
    obtain ⟨ha, f⟩ := Context.flatAt_some ha
    obtain ⟨hb, _⟩ := Context.flatAt_some hb
    simp only [Context.base] at ha hb
    simp only [blockSig, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at k ⊢
    obtain ⟨rfl, rfl⟩ := k
    exact ⟨⟨rfl, rfl⟩, FuncType.flat_iff.mp f⟩

theorem catch_moved {C D : Context} (around : Around C D) {c d : Catch} (h : c.Moved C.base D.base d) (k : c.valid C = true) : d.valid D = true := by
  obtain ⟨tag, ref, label⟩ := h
  have passes : ∀ ts, c.passes C = some ts → d.passes D = some ts ∧ ts.all ValType.flat = true := by
    intro ts hp
    have last : (if c.ref then [ValType.ref false (-23)] else []).all ValType.flat = true := by split <;> rfl
    cases hx : c.tag <;> cases hy : d.tag <;> rw [hx, hy] at tag
    case none.none =>
      simp only [Catch.passes, hx, hy, ref] at hp ⊢
      cases hp
      exact ⟨rfl, last⟩
    case some.some =>
      simp only [Catch.passes, hx, hy, ref, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hp ⊢
      obtain ⟨t, ht, _, rfl, rfl⟩ := hp
      obtain ⟨hu, f⟩ := tag.type ht
      exact ⟨⟨t, hu, _, rfl, rfl⟩, by rw [List.all_append, (FuncType.flat_iff.mp f).1, last]; rfl⟩
    all_goals cases tag
  unfold Catch.valid at k ⊢
  split at k
  · rename_i ts g hp hg
    obtain ⟨hp', f⟩ := passes ts hp
    obtain ⟨hg', fl⟩ := around.label hg
    simp only [hp', label, hg']
    exact allFit_flat f fl k
  · cases k

theorem caught_moved {C D : Context} {x y : Option Nat} (h : TagMoved C.base D.base x y) (k : caught C x = some ps) :
    caught D y = some ps ∧ ps.all ValType.flat = true := by
  match x, y, h with
  | none, none, _ => cases k; exact ⟨rfl, rfl⟩
  | some a, some b, h =>
    simp only [caught, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
    obtain ⟨t, ht, rfl⟩ := k
    obtain ⟨hu, f⟩ := h.type ht
    exact ⟨⟨t, hu, rfl⟩, (FuncType.flat_iff.mp f).1⟩

theorem CatchesMoved.valid {C D : Context} (around : Around C D) : ∀ {cs ds}, CatchesMoved C.base D.base cs ds → (∀ c ∈ cs, c.valid C = true) →
    ∀ d ∈ ds, d.valid D = true
  | _, _, .nil, _, _, m => by cases m
  | _, _, .cons x h, k, d, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact catch_moved around x (k _ List.mem_cons_self)
    · exact valid around h (fun c m => k c (List.mem_cons_of_mem _ m)) d m

mutual

/-- **Renumbered code stays well typed.** -/
theorem Typed.moved {C D : Context} (around : Around C D) : ∀ {a b : Code}, a.Moved C.base D.base b → ∀ {known s s' outs}, outs.all ValType.flat = true →
    StackMoved C D s s' → Typed C known a s outs → Typed D known b s' outs
  | .nil, _, .nil, _, _, _, _, fo, m, .nil fit => .nil (m.allFit_rev fo fit)
  | .op _ _, _, .op x h, _, _, _, _, fo, m, .op e k => by
    obtain ⟨_, _, rfl, mi, mb⟩ := m.split
    obtain ⟨_, e', mo⟩ := effect_moved around x.unbase mi e
    exact .op e' (nowKnown_moved around x.unbase ▸ Typed.moved around h fo (mo.append mb) k)
  | .op _ _, _, .op x h, _, _, _, _, fo, m, .final e k => by
    obtain ⟨_, _, rfl, mi, _⟩ := m.split
    exact .final (final_moved around x.unbase mi e) (nowKnown_moved around x.unbase ▸ Typed.moved around h fo (.bots _) k)
  | .block _ _ _, _, .block t h r, _, _, _, _, fo, m, .block sig fit k l => by
    obtain ⟨_, _, rfl, mi, mb⟩ := m.split
    obtain ⟨sig, fp, fr⟩ := blockSig_moved t sig
    exact .block sig (mi.allFit_rev fp fit) (Typed.moved (around.enter fr) h fr (.flat fp) k) (Typed.moved around r fo (.append (.flat fr) mb) l)
  | .loop _ _ _, _, .loop t h r, _, _, _, _, fo, m, .loop sig fit k l => by
    obtain ⟨_, _, rfl, mi, mb⟩ := m.split
    obtain ⟨sig, fp, fr⟩ := blockSig_moved t sig
    exact .loop sig (mi.allFit_rev fp fit) (Typed.moved (around.enter fp) h fr (.flat fp) k) (Typed.moved around r fo (.append (.flat fr) mb) l)
  | .cond _ _ _ _, _, .cond t h g r, _, _, _, _, fo, m, .cond sig fit k j l => by
    obtain ⟨_, _, rfl, mi, mb⟩ := m.split
    obtain ⟨sig, fp, fr⟩ := blockSig_moved t sig
    exact .cond sig (mi.allFit_rev (by simpa using fp) fit) (Typed.moved (around.enter fr) h fr (.flat fp) k)
      (Typed.moved (around.enter fr) g fr (.flat fp) j) (Typed.moved around r fo (.append (.flat fr) mb) l)
  | .tryTable _ _ _ _, _, .tryTable t cs h r, _, _, _, _, fo, m, .tryTable sig fit cv k l => by
    obtain ⟨_, _, rfl, mi, mb⟩ := m.split
    obtain ⟨sig, fp, fr⟩ := blockSig_moved t sig
    exact .tryTable sig (mi.allFit_rev fp fit) (cs.valid around cv) (Typed.moved (around.enter fr) h fr (.flat fp) k)
      (Typed.moved around r fo (.append (.flat fr) mb) l)
  | .tryCatch _ _ _ _, _, .tryCatch t h hs r, _, _, _, _, fo, m, .tryCatch sig fit k j l => by
    obtain ⟨_, _, rfl, mi, mb⟩ := m.split
    obtain ⟨sig, fp, fr⟩ := blockSig_moved t sig
    exact .tryCatch sig (mi.allFit_rev fp fit) (Typed.moved (around.enter fr) h fr (.flat fp) k) (Handled.moved around hs fr j)
      (Typed.moved around r fo (.append (.flat fr) mb) l)
  | .tryDelegate _ _ _ _, _, .tryDelegate t h r, _, _, _, _, fo, m, .tryDelegate sig fit k j l => by
    obtain ⟨_, _, rfl, mi, mb⟩ := m.split
    obtain ⟨sig, fp, fr⟩ := blockSig_moved t sig
    exact .tryDelegate sig (mi.allFit_rev fp fit) (Typed.moved (around.enter fr) h fr (.flat fp) k) (by rw [around.labels]; exact j)
      (Typed.moved around r fo (.append (.flat fr) mb) l)

theorem Handled.moved {C D : Context} (around : Around C D) : ∀ {a b : Handlers}, a.Moved C.base D.base b → ∀ {known rs}, rs.all ValType.flat = true →
    Handled C known a rs → Handled D known b rs
  | .nil, _, .nil, _, _, _, .nil => .nil
  | .on _ _ _, _, .on x h r, _, _, fr, .on c k l => by
    obtain ⟨c, fp⟩ := caught_moved x c
    exact .on c (Typed.moved (around.enter fr) h fr (.flat fp) k) (Handled.moved around r fr l)

end

end WasmLink
