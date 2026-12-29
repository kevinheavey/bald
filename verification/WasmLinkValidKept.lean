import WasmLinkValidLinked
import WasmLinkClaim

/-! A function that a linker keeps is valid if it was valid in its object file (`kept_valid`). That takes the stage `Code` of the claim about
whole links, the numbers of what the function uses, and `Agrees`: files agree on the types of globals and tables. -/
namespace WasmLink.Meaning
open CoreLink

/-! ## Index spaces -/

def funcOf : External → Option Nat | .func t => some t | _ => none
def tableOf : External → Option TableType | .table t => some t | _ => none
def memoryOf : External → Option Limits | .memory l => some l | _ => none
def tagOf : External → Option Nat | .tag t => some t | _ => none
def globalOf : External → Option GlobalType | .global t => some t | _ => none

/-- An index space: what the imports supply, then the module's own items. -/
def spaceOf (m : Module) (f : External → Option α) (own : Array α) : Array α := (m.imports.map (·.item)).filterMap f ++ own

theorem context_funcs {m c} : (Module.context m c).funcs = spaceOf m funcOf (m.functions.map (·.type)) := rfl
theorem context_tables {m c} : (Module.context m c).tables = spaceOf m tableOf m.tables := rfl
theorem context_memories {m c} : (Module.context m c).memories = spaceOf m memoryOf m.memories := rfl
theorem context_tags {m c} : (Module.context m c).tags = spaceOf m tagOf m.tags := rfl
theorem context_globals {m c} : (Module.context m c).globals = spaceOf m globalOf (m.globals.map (·.type)) := rfl

theorem filterMap_get {f : External → Option α} {test : External → Bool} (h : ∀ x, test x = (f x).isSome) :
    ∀ {is : List Import} {n : Nat}, ((is.map (·.item)).filterMap f)[n]? = (is.filter (test ·.item))[n]?.bind fun i : Import => f i.item
  | [], n => by simp
  | i::is, n => by
    have := h i.item
    cases e : f i.item with
    | none =>
      rw [e] at this
      simp only [List.map_cons, List.filterMap_cons, e, List.filter_cons, this, Option.isSome_none, Bool.false_eq_true, ite_false]
      exact filterMap_get h
    | some a =>
      rw [e] at this
      simp only [List.map_cons, List.filterMap_cons, e, List.filter_cons, this, Option.isSome_some, ite_true]
      cases n with
      | zero => simp [e]
      | succ n => simpa using filterMap_get h

theorem space_import {m : Module} {f : External → Option α} {own : Array α} {test : External → Bool} {n : Nat} {a : α} {i : Import} (h : ∀ x, test x = (f x).isSome)
    (k : (importsOf m test)[n]? = some i) (v : f i.item = some a) : (spaceOf m f own)[n]? = some a := by
  have : ((m.imports.map (·.item)).filterMap f)[n]? = some a := by
    rw [← Array.getElem?_toList] at k ⊢
    simp only [Array.toList_filterMap, Array.toList_map, importsOf, Array.toList_filter] at k ⊢
    rw [filterMap_get h, k]
    exact v
  unfold spaceOf
  rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp this).1]
  exact this

theorem space_size {m : Module} {f : External → Option α} {test : External → Bool} (h : ∀ x, test x = (f x).isSome) :
    ((m.imports.map (·.item)).filterMap f).size = (importsOf m test).size := by
  have lists : ∀ is : List Import, ((is.map (·.item)).filterMap f).length = (is.filter (test ·.item)).length := by
    intro is
    induction is with
    | nil => rfl
    | cons i is ih =>
      have := h i.item
      cases e : f i.item <;> rw [e] at this <;> simp only [List.map_cons, List.filterMap_cons, List.filter_cons, e, this, Option.isSome_none,
        Option.isSome_some, ite_true, Bool.false_eq_true, ite_false, List.length_cons, ih]
  have := lists m.imports.toList
  rw [← Array.toList_map, ← Array.toList_filterMap, ← Array.toList_filter, Array.length_toList, Array.length_toList] at this
  exact this

theorem space_own {m : Module} {f : External → Option α} {own : Array α} {test : External → Bool} {n : Nat} {a : α} (h : ∀ x, test x = (f x).isSome)
    (k : defined? m test own n = some a) : (spaceOf m f own)[n]? = some a := by
  unfold defined? at k
  dsimp only at k
  split at k
  · cases k
  · rename_i large
    unfold spaceOf
    rw [Array.getElem?_append_right (by rw [space_size h]; omega), space_size h]
    exact k

theorem defined_map {m : Module} {test : External → Bool} {own : Array α} {n : Nat} {a : α} {g : α → β} (k : defined? m test own n = some a) :
    defined? m test (own.map g) n = some (g a) := by
  unfold defined? at k ⊢
  dsimp only at k ⊢
  split at k
  · cases k
  · rename_i large
    rw [ite_eq_right large, Array.getElem?_map, k]
    rfl

/-- The import that a symbol names, in its index space. -/
theorem space_symbol {m : Module} {f : External → Option α} {own : Array α} {test : External → Bool} {j : Nat} {a : α} {i : Import} (h : ∀ x, test x = (f x).isSome)
    (k : m.imports[j]? = some i) (v : f i.item = some a) :
    (spaceOf m f own)[(m.imports.toList.take j).countP fun x => test x.item]? = some a := by
  refine space_import h (i := i) ?_ v
  rw [← Array.getElem?_toList] at k ⊢
  simp only [importsOf, Array.toList_filter]
  have t : test i.item = true := by rw [h, v]; rfl
  generalize m.imports.toList = is at k ⊢
  induction is generalizing j with
  | nil => simp at k
  | cons x is ih =>
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at k; subst k; simp [t]
    | succ j =>
      simp only [List.getElem?_cons_succ] at k
      have := ih k
      by_cases tx : test x.item = true
      · simpa [List.take_succ_cons, List.countP_cons, List.filter_cons, tx] using this
      · simpa [List.take_succ_cons, List.countP_cons, List.filter_cons, tx] using this

theorem func_test : ∀ x, isFunc x = (funcOf x).isSome := by intro x; cases x <;> rfl
theorem table_test : ∀ x, isTable x = (tableOf x).isSome := by intro x; cases x <;> rfl
theorem global_test : ∀ x, isGlobal x = (globalOf x).isSome := by intro x; cases x <;> rfl
theorem tag_test : ∀ x, isTag x = (tagOf x).isSome := by intro x; cases x <;> rfl

theorem typeAt_flat {m : Module} {c n} : typeAt m n = (Module.context m c).flatAt n := by
  unfold typeAt Context.flatAt
  congr 1

theorem linked_space {m : Module} {f : External → Option α} {own : Array α} (h : ∀ g, f (.global g) = none) : spaceOf (linked m) f own = spaceOf m f own := by
  unfold spaceOf linked
  congr 1
  rw [← Array.toList_inj]
  simp only [Array.toList_filterMap, Array.toList_map, List.map_map]
  rw [List.filterMap_map, List.filterMap_map]
  congr 1
  funext i
  simp only [Function.comp_apply]
  cases e : i.item <;> simp only [e]
  split <;> simp only [h, e]

/-! ## What the numbers of a finished module have to mean -/

/-- The type of the global that stands for a thing. For a definition of the linker's own it is the one in the module. -/
def Link.globalAt (l : Link) (im : Image) (out : Module) : Thing → Option GlobalType
  | .global f n => do return (← defined? (← l.files[f]?).module isGlobal (← l.files[f]?).module.globals n).type
  | .outside _ _ (.global t) => some t
  | .outside .. => none
  | t => do (spaceOf out globalOf (out.globals.map (·.type)))[← im.at t]?

/-- The same for tables. -/
def Link.tableAt (l : Link) (im : Image) (out : Module) : Thing → Option TableType
  | .table f n => do defined? (← l.files[f]?).module isTable (← l.files[f]?).module.tables n
  | .outside _ _ (.table t) => some t
  | .outside .. => none
  | t => do (spaceOf out tableOf out.tables)[← im.at t]?

/-- The types that an object file gives to its globals and tables. -/
def globalsOf (m : Module) : Array GlobalType := spaceOf (linked m) globalOf (m.globals.map (·.type))
def tablesOf (m : Module) : Array TableType := spaceOf m tableOf m.tables

/-- **Agreement.** What a function of file `f` uses is in the module as the file declares it. The stages say this of functions and tags.
Linkers refuse files that disagree on the type of a global or table. -/
structure Agrees (l : Link) (im : Image) (out : Module) (f : Nat) (o : ObjectFile) (body : ByteArray) (fixups : List Fixup) : Prop where
  /-- If the file has a memory, it is one of the right width. -/
  memory : (memory? o.module).map (·.wide) = some l.options.wide ∨ spaceOf o.module memoryOf o.module.memories = #[]
  /-- Indices fit in their fields. -/
  small : ∀ fx ∈ fixups, ∀ t, l.claim im f none fx = .ok (.thing t 0) → fx.kind ∈ [0, 7, 20, 10] → ∀ n, im.at t = some n → n < 2^32
  global : ∀ fx ∈ fixups, fx.kind = 7 → ∀ i s t, fx.target = .symbol i → o.symbols[i]? = some s → l.claim im f none fx = .ok (.thing t 0) →
    ∃ h, l.globalAt im out t = some h ∧ if s.kind = .global
      then ∀ n g, indexOf o.module s = some n → (globalsOf o.module)[n]? = some g → g.type.flat = true ∧ h.type = g.type
      else h.type = pointerType out
  /-- Addresses in globals are as wide in the file. -/
  pointer : ∀ fx ∈ fixups, fx.kind = 7 → ∀ i s, fx.target = .symbol i → o.symbols[i]? = some s → s.kind ≠ .global →
    pointerType o.module = pointerType out
  /-- Files declare some globals as mutable that are not. That only matters for `global.set`. -/
  assigned : ∀ fx ∈ fixups, 0 < fx.offset → byteOf body (fx.offset-1) = some 0x24 → ∀ t h,
    l.claim im f none fx = .ok (.thing t 0) → l.globalAt im out t = some h → h.mutable = true
  table : ∀ fx ∈ fixups, fx.kind = 20 → ∀ i s t n T, fx.target = .symbol i → o.symbols[i]? = some s → l.claim im f none fx = .ok (.thing t 0) →
    indexOf o.module s = some n → (tablesOf o.module)[n]? = some T → ∃ U, l.tableAt im out t = some U ∧ T.Alike U
  /-- Code can use table 0 without a relocation. -/
  plain : related o body fixups false = true ∨ ∀ T, (tablesOf o.module)[0]? = some T →
    ∃ U, (spaceOf out tableOf out.tables)[0]? = some U ∧ T.Alike U
  /-- `ref.func` can only name a function that something outside of the code names. -/
  reference : ∀ fx ∈ fixups, 0 < fx.offset → byteOf body (fx.offset-1) = some 0xd2 → ∀ i, fx.target = .symbol i →
    ∃ t n, l.callee f i = .ok (.thing t 0) ∧ im.at t = some n ∧ n ∈ out.declares

theorem functionAt_type {m : Module} {c k t body} (h : functionAt m k = some (t, body)) : (m.context c).funcType k = some t ∧ t.flat = true ∧
    ∃ g, defined? m isFunc m.functions k = some g ∧ typeAt m g.type = some t ∧ g.body.toList = body := by
  simp only [functionAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨g, hg, u, hu, rfl, rfl⟩ := h
  have flat := Context.flatAt_some (typeAt_flat (c := c) ▸ hu)
  refine ⟨?_, flat.2, g, hg, hu, rfl⟩
  simp only [Context.funcType, context_funcs, space_own func_test (defined_map hg), Option.bind_eq_bind, Option.bind_some]
  exact flat.1

theorem memory_context {m : Module} {c l} (h : memory? m = some l) : (m.context c).memories = #[l] := by
  unfold memory? at h
  split at h
  · rename_i e
    cases h
    rw [context_memories, ← Array.toList_inj]
    simp only [spaceOf, Array.toList_append, Array.toList_filterMap, Array.toList_map, List.filterMap_map]
    exact e
  · cases h

/-- Which definitions of the linker's own code can call. -/
theorem Link.referent_made {l : Link} {f i s name off} (hs : l.symbol? (f, i) = some s) (k : s.kind = .func)
    (h : l.referent f i = .ok (.thing (.made name) off)) : name = "__wasm_call_ctors" ∨ name = threadName := by
  have defs : ∀ {g} {d : Symbol}, d.kind = .func → l.definition g d ≠ .ok (.thing (.made name) off) := by
    intro g d kd e
    unfold definition at e
    rw [kd] at e
    split at e <;> simp_all
  unfold referent at h
  simp only [symbol?, Option.bind_eq_some_iff] at hs
  obtain ⟨o, ho, hs⟩ := hs
  obtain ⟨_, ho', h⟩ := bind_ok.mp h
  cases ho.symm.trans (must_ok ho')
  obtain ⟨_, hs', h⟩ := bind_ok.mp h
  cases hs.symm.trans (must_ok hs')
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    exact absurd h (defs k)
  split at h
  · obtain ⟨d, _, h⟩ := bind_ok.mp h
    obtain ⟨_, kd, h⟩ := bind_ok.mp h
    exact absurd h (defs ((of_decide_eq_true (require_ok.mp kd)).trans k))
  · unfold undefined at h
    simp only [k] at h
    split at h
    · rename_i made
      obtain ⟨_, _, h⟩ := bind_ok.mp h
      cases h
      have : isMade l.options .func (l.options.means s.name) = true := by
        have := made.1
        simp only [makes, Bool.and_eq_true] at this
        exact this.1.1
      simp only [isMade, madeFunctions, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with e | e | e
      · exact .inl e
      · exact .inr e
      · exact absurd e made.2
    · clear defs hs ho hs' ho'
      generalize l.options.means s.name = m at h
      exfalso
      repeat' first
        | (cases h; done)
        | obtain ⟨_, _, h⟩ := bind_ok.mp h
        | split at h

theorem used_type {l : Link} {f i t T} (h : l.typeOf t = some T) :
    l.typeOf (l.used f i t) = some T ∧ ∀ name, l.used f i t = .made name → t = .made name := by
  unfold Link.used
  cases t <;> try simp only [Link.typeOf, reduceCtorEq] at h
  case func =>
    dsimp only
    split
    · rename_i shape _ e
      have e : (some T).map Shape.func = some shape := h ▸ e
      cases e
      split
      · exact ⟨rfl, fun _ h => by cases h⟩
      · exact ⟨h, fun _ h => by cases h⟩
    · exact ⟨h, fun _ h => by cases h⟩
  all_goals
    dsimp only
    split
    · rename_i e; cases e
    · exact ⟨h, fun _ h => h⟩

/-- The numbers mean what the inputs say, as the stages `Code` and `Spaces` state. -/
structure Stands (l : Link) (im : Image) (out : Module) : Prop where
  placed : ∀ t n, im.at t = some n → (match t with | .func .. | .global .. | .table .. | .tag .. | .outside .. | .made _ => True | _ => False) →
    l.Placed out im n t
  width : (memory? out).map (·.wide) = some l.options.wide

theorem Stands.pointer {l : Link} {im out} (h : Stands l im out) : pointerType out = if l.options.wide then .i64 else .i32 := by
  obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.mp h.width
  simp only [pointerType, wideMemory, hm, Option.any_some, e]

theorem Stands.func {l : Link} {im out c t n T} (h : Stands l im out) (a : im.at t = some n) (ht : l.typeOf t = some T)
    (made : ∀ name, t = .made name → name = "__wasm_call_ctors" ∨ name = threadName) :
    (out.context c).funcType n = some T ∧ T.flat = true := by
  cases t <;> try simp only [Link.typeOf, reduceCtorEq] at ht
  case func =>
    obtain ⟨o, g, type, _, k, body, ho, _, hg, _, hT, runs, at_, _⟩ := h.placed _ _ a trivial
    simp only [ho, hg, Option.bind_eq_bind, Option.bind_some] at ht
    cases hT.symm.trans ht
    rcases runs with rfl | ⟨_, f, _⟩
    · exact ⟨(functionAt_type at_).1, (functionAt_type (c := c) at_).2.1⟩
    · exact ⟨(functionAt_type f).1, (functionAt_type (c := c) f).2.1⟩
  case outside module name shape =>
    cases shape <;> first | (cases ht; done) | skip
    cases ht
    obtain ⟨i, hi, _, _, s⟩ := h.placed _ _ a trivial
    cases e : i.item <;> simp only [shape?, e, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, Option.some.injEq] at s
    obtain ⟨u, hu, hs⟩ := s
    cases hs
    have flat := Context.flatAt_some (typeAt_flat (c := c) ▸ hu)
    refine ⟨?_, flat.2⟩
    simp only [Context.funcType, context_funcs, space_import func_test hi (by rw [e]; rfl), Option.bind_eq_bind, Option.bind_some]
    exact flat.1
  case made name =>
    have p := h.placed _ _ a trivial
    rcases made name rfl with rfl | rfl
    · obtain ⟨_, _, _, at_, _⟩ := p
      cases ht
      exact ⟨(functionAt_type at_).1, (functionAt_type (c := c) at_).2.1⟩
    · obtain ⟨e, set, _⟩ := p
      simp only [setup?, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at set
      obtain ⟨_, _, ty, body, at_, k⟩ := set
      split at k
      · cases k
      · rename_i same
        simp only [Decidable.not_not] at same
        subst same
        have : T = ⟨[pointerType out], []⟩ := by rw [h.pointer]; cases ht; rfl
        subst this
        exact ⟨(functionAt_type at_).1, (functionAt_type (c := c) at_).2.1⟩

theorem Stands.tag {l : Link} {im out c t n T} (h : Stands l im out) (a : im.at t = some n) (ht : l.tagType t = some T) :
    (out.context c).tagType n = some T ∧ T.flat = true := by
  cases t <;> try simp only [Link.tagType, reduceCtorEq] at ht
  case tag =>
    obtain ⟨o, t, u, type, ho, hg, hT, hu, at_⟩ := h.placed _ _ a trivial
    simp only [ho, hg, Option.bind_eq_bind, Option.bind_some] at ht
    cases hT.symm.trans ht
    have flat := Context.flatAt_some (typeAt_flat (c := c) ▸ at_)
    refine ⟨?_, flat.2⟩
    simp only [Context.tagType, context_tags, space_own tag_test hu, Option.bind_eq_bind, Option.bind_some]
    exact flat.1
  case outside module name shape =>
    cases shape <;> first | (cases ht; done) | skip
    cases ht
    obtain ⟨i, hi, _, _, s⟩ := h.placed _ _ a trivial
    cases e : i.item <;> simp only [shape?, e, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, Option.some.injEq] at s
    obtain ⟨u, hu, hs⟩ := s
    cases hs
    have flat := Context.flatAt_some (typeAt_flat (c := c) ▸ hu)
    refine ⟨?_, flat.2⟩
    simp only [Context.tagType, context_tags, space_import tag_test hi (by rw [e]; rfl), Option.bind_eq_bind, Option.bind_some]
    exact flat.1

theorem Stands.global {l : Link} {im out c t n g} (h : Stands l im out) (a : im.at t = some n) (ht : l.globalAt im out t = some g) :
    (Module.context out c).globals[n]? = some g := by
  rw [context_globals]
  cases t <;> simp only [Link.globalAt, a, Option.bind_eq_bind, Option.bind_some] at ht <;> try exact ht
  case global =>
    obtain ⟨o, x, y, ho, hx, hy, e, _⟩ := h.placed _ _ a trivial
    simp only [ho, hx, Option.bind_some, Option.pure_def, Option.some.injEq] at ht
    subst ht
    rw [← e]
    exact space_own global_test (defined_map hy)
  case outside module name shape =>
    cases shape <;> first | (cases ht; done) | skip
    cases ht
    obtain ⟨i, hi, _, _, s⟩ := h.placed _ _ a trivial
    cases e : i.item <;> simp only [shape?, e, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, Option.some.injEq, Shape.global.injEq] at s
    subst s
    exact space_import global_test hi (by rw [e]; rfl)

theorem Stands.table {l : Link} {im out c t n T} (h : Stands l im out) (a : im.at t = some n) (ht : l.tableAt im out t = some T) :
    (Module.context out c).tables[n]? = some T := by
  rw [context_tables]
  cases t <;> simp only [Link.tableAt, a, Option.bind_eq_bind, Option.bind_some] at ht <;> try exact ht
  case table =>
    obtain ⟨o, x, ho, hx, hy⟩ := h.placed _ _ a trivial
    simp only [ho, Option.bind_some] at ht
    cases hx.symm.trans ht
    exact space_own table_test hy
  case outside module name shape =>
    cases shape <;> first | (cases ht; done) | skip
    cases ht
    obtain ⟨i, hi, _, _, s⟩ := h.placed _ _ a trivial
    cases e : i.item <;> simp only [shape?, e, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, Option.some.injEq, Shape.table.injEq] at s
    subst s
    exact space_import table_test hi (by rw [e]; rfl)

/-! ## The body of a kept function -/

theorem callee_symbol {l : Link} {f i r} (h : l.callee f i = .ok r) : ∃ T, l.declared f i = some T ∧
    ((∃ t off, l.referent f i = .ok (.thing t off) ∧ l.typeOf t = some T ∧ r = .thing (l.used f i t) 0) ∨ r = .trap T) := by
  obtain ⟨T, hT, h⟩ := bind_ok.mp h
  refine ⟨T, must_ok hT, ?_⟩
  obtain ⟨x, hx, h⟩ := bind_ok.mp h
  split at h
  · split at h
    · cases h; exact .inl ⟨_, _, hx, ‹_›, rfl⟩
    · cases h; exact .inr rfl
  · cases h; exact .inr rfl

/-- The type that a file gives to a function is that in its own module. -/
theorem declared_type {l : Link} {f i n T o s c} (ho : l.files[f]? = some o) (hs : o.symbols[i]? = some s) (k : s.kind = .func)
    (hn : indexOf o.module s = some n) (h : l.declared f i = some T) :
    ∃ a, ((linked o.module).context c).funcs[n]? = some a ∧ ((linked o.module).context c).flatAt a = some T := by
  have same : ((linked o.module).context c).funcs = spaceOf o.module funcOf (o.module.functions.map (·.type)) := linked_space fun _ => rfl
  rw [same]
  simp only [Link.declared, ho, hs, Option.bind_eq_bind, Option.bind_some] at h
  unfold indexOf at hn
  split at h
  · rename_i m hd
    rw [hd] at hn
    cases hn
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, ht⟩ := h
    exact ⟨g.type, space_own func_test (defined_map hg), (typeAt_flat (c := c)).symm.trans ht⟩
  · rename_i j hd hi
    rw [hd, hi] at hn
    cases hn
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h
    · rename_i t e
      refine ⟨t, ?_, (typeAt_flat (c := c)).symm.trans h⟩
      rw [k]
      exact space_symbol func_test hx (by rw [e]; rfl)
    · cases h
  · cases h

theorem declared_tag {l : Link} {f i n T o s c} (ho : l.files[f]? = some o) (hs : o.symbols[i]? = some s) (k : s.kind = .tag)
    (hn : indexOf o.module s = some n) (h : l.tagDeclared f i = some T) : ((linked o.module).context c).tagType n = some T := by
  have same : ((linked o.module).context c).tags = spaceOf o.module tagOf o.module.tags := linked_space fun _ => rfl
  have flat : ∀ {a}, typeAt o.module a = some T → ((linked o.module).context c).types[a]? = some T := fun h =>
    (Context.flatAt_some ((typeAt_flat (c := c)).symm.trans h)).1
  simp only [Context.tagType, same]
  simp only [Link.tagDeclared, ho, hs, Option.bind_eq_bind, Option.bind_some] at h
  unfold indexOf at hn
  split at h
  · rename_i m hd
    rw [hd] at hn
    cases hn
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, ht⟩ := h
    rw [space_own tag_test hg]
    exact flat ht
  · rename_i j hd hi
    rw [hd, hi] at hn
    cases hn
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h
    · rename_i t e
      have look : (spaceOf o.module tagOf o.module.tags)[(o.module.imports.toList.take j).countP fun x => importTest .tag x.item]? = some t :=
        space_symbol tag_test hx (by rw [e]; rfl)
      rw [k, look]
      exact flat h
    · cases h
  · cases h

theorem named_symbol {l : Link} {f i kind c} (h : Link.claim.named l f i kind = .ok c) : ∃ t, c = .thing t 0 := by
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨r, _, h⟩ := bind_ok.mp h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem memories_of {m : Module} {c l} (h : memory? m = some l) : ((linked m).context c).memories = #[l] := by
  have : ((linked m).context c).memories = (m.context c).memories := linked_space fun _ => rfl
  rw [this, memory_context h]

/-- A global that a loader sets is as wide as an address, whatever the file says. -/
theorem loaded_type {m : Module} {n g} (h : loaded m n = true) (k : (globalsOf m)[n]? = some g) : g.type = pointerType m := by
  simp only [loaded, Option.any_eq_true] at h
  obtain ⟨i, hi, got⟩ := h
  have own : isGlobal i.item = true := by
    have := Array.mem_of_getElem? hi
    simp only [importsOf, Array.mem_filter] at this
    exact this.2
  obtain ⟨g', hg⟩ : ∃ g', i.item = .global g' := by cases e : i.item <;> simp [e, isGlobal] at own; exact ⟨_, rfl⟩
  have there : (importsOf (linked m) isGlobal)[n]? = some {i with item := .global {g' with type := pointerType m}} := by
    rw [← Array.getElem?_toList] at hi ⊢
    simp only [importsOf, linked, Array.toList_filter, Array.toList_map] at hi ⊢
    rw [List.filter_map, List.getElem?_map]
    refine (congrArg (Option.map _) (congrArg (fun l : List Import => l[n]?) (List.filter_congr (q := fun x => isGlobal x.item) fun x _ => ?_))).trans ?_
    · simp only [Function.comp_apply]
      cases e : x.item <;> simp only [e]
      split <;> simp only [e, isGlobal]
    rw [hi]
    simp only [Option.map_some, hg, got, ite_true]
  have := space_import (f := globalOf) (own := m.globals.map (·.type)) global_test there rfl
  cases (show (globalsOf m)[n]? = _ from this).symm.trans k
  rfl

theorem declared_mem {m : Module} {c n} (h : n ∈ m.declares) (small : n < (m.context c).funcs.size) : (m.context c).declared[n]? = some true := by
  have grow : ∀ (fs : List Nat) (row : Array Bool), n < row.size → (n ∈ fs ∨ row[n]? = some true) →
      (fs.foldl (fun row f => row.setIfInBounds f true) row)[n]? = some true := by
    intro fs
    induction fs with
    | nil => intro row _ h; simpa using h
    | cons f fs ih =>
      intro row size h
      refine ih _ (by simpa using size) ?_
      by_cases e : f = n
      · right; subst e; simp [size]
      · rcases h with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm e
          · exact .inl h
        · right; rw [Array.getElem?_setIfInBounds_ne e]; exact h
  exact grow _ _ (by simp only [Array.size_replicate]; exact small) (.inl h)

/-- What `takes` says of a field that names a symbol of its own kind. -/
theorem takes_symbol {o : ObjectFile} {fx : Fixup} {n kind} (h : (match fx.target with
    | .symbol i => (o.symbols[i]?).any fun s => s.kind = kind && indexOf o.module s = some n
    | .type _ => false) = true) : ∃ i s, fx.target = .symbol i ∧ o.symbols[i]? = some s ∧ s.kind = kind ∧ indexOf o.module s = some n := by
  split at h
  · rename_i i e
    obtain ⟨s, hs, h⟩ := (Option.any_eq_true _ _).mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨i, s, e, hs, h.1, h.2⟩
  · cases h

/-- The numbers of a kept function's body mean in the module what those of its object file meant there. -/
theorem kept_renumbers {zero : Bool} {l : Link} {im : Image} {out : Module} {f : Nat} {o : ObjectFile} {body : ByteArray} {fixups : List Fixup} {vals c d}
    (st : Stands l im out) (agree : Agrees l im out f o body fixups) (ho : l.files[f]? = some o)
    (plain : zero = true → ∀ T, (tablesOf o.module)[0]? = some T → ∃ U, (spaceOf out tableOf out.tables)[0]? = some U ∧ T.Alike U)
    (from_ : ∀ p ∈ vals, p.1 ∈ fixups)
    (claims : ∀ p ∈ vals, ∃ c format role, field? p.1.kind = some (format, role) ∧ l.claim im f none p.1 = .ok c ∧ c.Holds out im format.bits p.2) :
    Renumbers o zero body ((linked o.module).context c).base (out.context d).base vals := by
  have flatC : ∀ {n}, typeAt o.module n = ((linked o.module).context c).base.flatAt n := typeAt_flat (m := linked o.module) (c := c)
  have flatD : ∀ {n}, typeAt out n = (out.context d).base.flatAt n := typeAt_flat
  -- The number of a thing whose field has room for it.
  have fits : ∀ {t value n}, im.at t = some n → n < 2^32 → (Claim.thing t 0).Holds out im 32 value → value = n := by
    intro t value n a small h
    obtain ⟨m, b, e⟩ := h
    cases a.symm.trans b
    omega
  have func : ∀ {fx n'}, (fx, n') ∈ vals → ∀ {n}, Slot.takes o n fx .func = true →
      ∃ i s T, fx.target = .symbol i ∧ o.symbols[i]? = some s ∧ s.kind = .func ∧ indexOf o.module s = some n ∧ l.declared f i = some T ∧
        (out.context d).funcType n' = some T ∧ T.flat = true := by
    intro fx n' m n t
    simp only [Slot.takes, Bool.and_eq_true, decide_eq_true_eq] at t
    obtain ⟨kind, t⟩ := t
    obtain ⟨i, s, ht, hs, ks, hn⟩ := takes_symbol t
    obtain ⟨cl, format, role, hf, hc, holds⟩ := claims _ m
    have small := agree.small _ (from_ _ m)
    dsimp only at hf hc holds small
    rw [kind] at hf small
    cases hf
    have hc' := hc
    simp only [Link.claim, kind, field?, must, ht] at hc
    obtain ⟨_, k, hc⟩ := bind_ok.mp hc
    cases k
    obtain ⟨r, hr, hc⟩ := bind_ok.mp hc
    obtain ⟨T, hT, r'⟩ := callee_symbol hr
    refine ⟨i, s, T, ht, hs, ks, hn, hT, ?_⟩
    rcases r' with ⟨t, off, ref, ty, rfl⟩ | rfl
    · cases hc
      obtain ⟨u1, u2⟩ := used_type (f := f) (i := i) ty
      obtain ⟨m, a, _⟩ := id holds
      cases fits a (small _ hc' (by simp) _ a) holds
      exact st.func a u1 fun name e => Link.referent_made (by simp [Link.symbol?, ho, hs]) ks (u2 name e ▸ ref)
    · cases hc
      obtain ⟨_, at_, _⟩ := holds
      exact ⟨(functionAt_type at_).1, (functionAt_type (c := d) at_).2.1⟩
  have own : ∀ {fx n'}, (fx, n') ∈ vals → fx.kind = 7 → ∀ {i s n g}, fx.target = .symbol i → o.symbols[i]? = some s → s.kind = .global →
      indexOf o.module s = some n → (globalsOf o.module)[n]? = some g →
      ∃ h, (Module.context out d).globals[n']? = some h ∧ g.type.flat = true ∧ h.type = g.type ∧
        (0 < fx.offset → byteOf body (fx.offset-1) = some 0x24 → h.mutable = true) := by
    intro fx n' m kind i s n g ht hs ks hn hg
    obtain ⟨cl, format, role, hf, hc, holds⟩ := claims _ m
    have small := agree.small _ (from_ _ m)
    dsimp only at hf hc holds small
    rw [kind] at hf small
    cases hf
    have hc' := hc
    simp only [Link.claim, kind, field?, must, ht] at hc
    obtain ⟨_, k, hc⟩ := bind_ok.mp hc
    cases k
    obtain ⟨s', hs', hc⟩ := bind_ok.mp hc
    have : s' = s := by
      have := must_ok hs'
      simpa [Link.symbol?, ho, hs, eq_comm] using this
    subst this
    rw [ite_eq_left ks] at hc
    obtain ⟨t', rfl⟩ := named_symbol hc
    obtain ⟨h, hh, rule⟩ := agree.global _ (from_ _ m) kind i s' t' ht hs hc'
    rw [ite_eq_left ks] at rule
    obtain ⟨num, a, _⟩ := id holds
    cases fits a (small _ hc' (by simp) _ a) holds
    obtain ⟨f, e⟩ := rule n g hn hg
    exact ⟨h, st.global a hh, f, e, fun pos op => agree.assigned _ (from_ _ m) pos op t' h hc' hh⟩
  have pointer_flat : (pointerType out).flat = true := by rw [st.pointer]; split <;> rfl
  constructor
  case func =>
    intro p n n' h
    rcases h with ⟨fx, m, t, _⟩ | ⟨b, _⟩
    · obtain ⟨i, s, T, ht, hs, ks, hn, hT, hD, flat⟩ := func m t
      intro U hU
      refine ⟨T, hD, ?_⟩
      obtain ⟨a, ha, fa⟩ := declared_type (c := c) ho hs ks hn hT
      have : ((linked o.module).context c).funcType n = some T := by
        simp only [Context.funcType, ha, Option.bind_eq_bind, Option.bind_some]
        exact (Context.flatAt_some fa).1
      cases this.symm.trans hU
      exact ⟨flat, rfl⟩
    · cases b
  case reference =>
    intro p n n' op h
    rcases h with ⟨fx, m, t, at_⟩ | ⟨b, _⟩
    · obtain ⟨i, s, T, ht, hs, ks, hn, hT, hD, flat⟩ := func m t
      obtain ⟨t', num, callee, a, named⟩ := agree.reference _ (from_ _ m) (show 0 < fx.offset by omega)
        (show byteOf body (fx.offset-1) = some 0xd2 by rw [at_]; exact op) i ht
      obtain ⟨cl, format, role, hf, hc, holds⟩ := claims _ m
      have small := agree.small _ (from_ _ m)
      simp only [Slot.takes, Bool.and_eq_true, decide_eq_true_eq] at t
      dsimp only at hf hc holds small
      rw [t.1] at hf small
      cases hf
      have hc' := hc
      simp only [Link.claim, t.1, field?, must, ht] at hc
      obtain ⟨_, k, hc⟩ := bind_ok.mp hc
      cases k
      obtain ⟨r, hr, hc⟩ := bind_ok.mp hc
      cases callee.symm.trans hr
      cases hc
      cases fits a (small _ hc' (by simp) _ a) holds
      simp only [Context.funcType, Option.bind_eq_bind, Option.bind_eq_some_iff] at hD
      obtain ⟨b, hb, tb⟩ := hD
      refine ⟨?_, declared_mem named (Array.getElem?_eq_some_iff.mp hb).1⟩
      intro x hx
      obtain ⟨y, hy, fy⟩ := declared_type (c := c) ho hs ks hn hT
      cases hy.symm.trans hx
      refine ⟨b, hb, T, fy, ?_⟩
      simp only [Context.flatAt, Context.base, tb, Option.filter_some, flat, ite_true]
    · cases b
  case type =>
    intro p n n' h
    have : ∃ fx, (fx, n') ∈ vals ∧ fx.kind = 6 ∧ fx.target = .type n := by
      rcases h with (⟨fx, m, t, _⟩ | ⟨b, _⟩) | (⟨fx, m, t, _⟩ | ⟨b, _⟩)
      · simp only [Slot.takes, Bool.and_eq_true, decide_eq_true_eq] at t; exact ⟨fx, m, t⟩
      · cases b
      · simp only [Slot.takes, Bool.and_eq_true, decide_eq_true_eq] at t; exact ⟨fx, m, t⟩
      · cases b
    obtain ⟨fx, m, kind, ht⟩ := this
    obtain ⟨cl, format, role, hf, hc, holds⟩ := claims _ m
    dsimp only at hf hc holds
    simp only [Link.claim, kind, field?, must, ht, ho] at hc
    obtain ⟨_, k, hc⟩ := bind_ok.mp hc
    cases k
    obtain ⟨_, k, hc⟩ := bind_ok.mp hc
    cases k
    obtain ⟨T, k, hc⟩ := bind_ok.mp hc
    cases hc
    exact ⟨T, flatC ▸ must_ok k, flatD ▸ holds⟩
  case global =>
    intro p n n' h g hg
    rcases h with ⟨fx, m, t, _⟩ | ⟨b, _⟩
    · simp only [Slot.takes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
      obtain ⟨kind, t | ⟨got, t⟩⟩ := t
      · obtain ⟨i, s, ht, hs, ks, hn⟩ := takes_symbol t
        obtain ⟨h, hh, f, e, _⟩ := own m kind ht hs ks hn hg
        exact ⟨h, hh, f, e⟩
      · suffices (∃ h, (Module.context out d).globals[n']? = some h ∧ h.type = pointerType out) ∧ pointerType o.module = pointerType out by
          obtain ⟨⟨h, hh, e⟩, pointers⟩ := this
          have width := (loaded_type got hg).trans pointers
          exact ⟨h, hh, width ▸ pointer_flat, e.trans width.symm⟩
        split at t
        case h_2 => cases t
        rename_i i ht
        obtain ⟨s, hs, ks⟩ := (Option.any_eq_true _ _).mp t
        have ks : s.kind ≠ .global := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at ks
          rcases ks with k | k <;> rw [k] <;> simp
        obtain ⟨cl, format, role, hf, hc, holds⟩ := claims _ m
        have small := agree.small _ (from_ _ m)
        dsimp only at hf hc holds small
        rw [kind] at hf small
        cases hf
        have hc' := hc
        simp only [Link.claim, kind, field?, must, ht] at hc
        obtain ⟨_, k, hc⟩ := bind_ok.mp hc
        cases k
        obtain ⟨s', hs', hc⟩ := bind_ok.mp hc
        have : s' = s := by
          have := must_ok hs'
          simpa [Link.symbol?, ho, hs, eq_comm] using this
        subst this
        rw [ite_eq_right ks] at hc
        obtain ⟨r, _, hc⟩ := bind_ok.mp hc
        refine ⟨?_, agree.pointer _ (from_ _ m) kind i s' ht hs ks⟩
        have holding : ∀ {a}, HoldsAddress out n' a → ∃ h, (Module.context out d).globals[n']? = some h ∧ h.type = pointerType out := by
          rintro a ⟨_, g, hg, e⟩
          exact ⟨g.type, space_own global_test (defined_map hg), e⟩
        split at hc
        · cases hc
          dsimp only at hc' holds
          split at holds
          · rename_i t' _ loader
            rw [ite_eq_left loader] at hc'
            obtain ⟨h, hh, rule⟩ := agree.global _ (from_ _ m) kind i s' _ ht hs hc'
            rw [ite_eq_right ks] at rule
            obtain ⟨num, a, _⟩ := id holds
            cases fits a (small _ hc' (by simp) _ a) holds
            exact ⟨h, st.global a hh, rule⟩
          · split at holds
            · obtain ⟨_, _, _, ⟨g, hg, e⟩, _⟩ := holds
              exact ⟨g.type, space_own global_test (defined_map hg), by rw [e]⟩
            · obtain ⟨_, _, held⟩ := holds
              exact holding held
        · cases hc; exact holding holds
        · cases hc; exact holding holds
        · obtain ⟨_, _, hc⟩ := bind_ok.mp hc
          cases hc
          exact holding holds
    · cases b
  case assigned =>
    intro p n n' op h g hg
    rcases h with ⟨fx, m, t, at_⟩ | ⟨b, _⟩
    · simp only [Slot.takes, Bool.and_eq_true, decide_eq_true_eq] at t
      obtain ⟨i, s, ht, hs, ks, hn⟩ := takes_symbol t.2
      obtain ⟨h, hh, f, e, writes⟩ := own m t.1 ht hs ks hn hg
      exact ⟨h, hh, f, e, fun _ => writes (show 0 < fx.offset by omega) (show byteOf body (fx.offset-1) = some 0x24 by rw [at_]; exact op)⟩
    · cases b
  case table =>
    intro p n n' h T hT
    replace hT : (tablesOf o.module)[n]? = some T := by
      rw [show tablesOf o.module = ((linked o.module).context c).tables from (linked_space fun _ => rfl).symm]; exact hT
    rcases h with ⟨fx, m, t, _⟩ | ⟨b, e⟩
    · simp only [Slot.takes, Bool.and_eq_true, decide_eq_true_eq] at t
      obtain ⟨kind, t⟩ := t
      obtain ⟨i, s, ht, hs, ks, hn⟩ := takes_symbol t
      obtain ⟨cl, format, role, hf, hc, holds⟩ := claims _ m
      have small := agree.small _ (from_ _ m)
      dsimp only at hf hc holds small
      rw [kind] at hf small
      cases hf
      have hc' := hc
      simp only [Link.claim, kind, field?, must, ht] at hc
      obtain ⟨_, k, hc⟩ := bind_ok.mp hc
      cases k
      obtain ⟨t', rfl⟩ := named_symbol hc
      obtain ⟨U, hU, al⟩ := agree.table _ (from_ _ m) kind i s t' n T ht hs hc' hn hT
      obtain ⟨num, a, _⟩ := id holds
      cases fits a (small _ hc' (by simp) _ a) holds
      exact ⟨U, st.table a hU, al⟩
    · subst e
      simp only [Slot.bare, Bool.and_eq_true, decide_eq_true_eq] at b
      obtain ⟨b, rfl⟩ := b
      exact plain b T hT
  case tag =>
    intro p n n' h T hT
    rcases h with ⟨fx, m, t, _⟩ | ⟨b, _⟩
    · simp only [Slot.takes, Bool.and_eq_true, decide_eq_true_eq] at t
      obtain ⟨kind, t⟩ := t
      obtain ⟨i, s, ht, hs, ks, hn⟩ := takes_symbol t
      obtain ⟨cl, format, role, hf, hc, holds⟩ := claims _ m
      have small := agree.small _ (from_ _ m)
      dsimp only at hf hc holds small
      rw [kind] at hf small
      cases hf
      have hc' := hc
      simp only [Link.claim, kind, field?, must, ht] at hc
      obtain ⟨_, k, hc⟩ := bind_ok.mp hc
      cases k
      obtain ⟨t', ht', hc⟩ := bind_ok.mp hc
      cases hc
      obtain ⟨_, _, ht'⟩ := bind_ok.mp ht'
      obtain ⟨_, _, ht'⟩ := bind_ok.mp ht'
      obtain ⟨U, hU, ht'⟩ := bind_ok.mp ht'
      obtain ⟨r, _, ht'⟩ := bind_ok.mp ht'
      split at ht'
      · obtain ⟨_, ty, ht'⟩ := bind_ok.mp ht'
        cases ht'
        cases (declared_tag (c := c) ho hs ks hn (must_ok hU)).symm.trans hT
        obtain ⟨num, a, _⟩ := id holds
        cases fits a (small _ hc' (by simp) _ a) holds
        have := st.tag (c := d) a (of_decide_eq_true (require_ok.mp ty))
        exact ⟨_, this.1, this.2, rfl⟩
      · cases ht'
    · cases b
  case memory =>
    intro w hw
    obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.mp st.width
    rcases agree.memory with same | none_
    case inr =>
      have : ((linked o.module).context c).memories = #[] := (linked_space fun _ => rfl).trans none_
      simp [Context.base, this] at hw
    obtain ⟨x, hx, ex⟩ := Option.map_eq_some_iff.mp same
    simp only [Context.base, memories_of hx] at hw
    cases hw
    exact ⟨y, by simp only [Context.base, memory_context hy]; rfl, ey.trans ex.symm⟩
  case wide =>
    intro w x hx
    obtain ⟨y, hy⟩ : ∃ y, memory? o.module = some y := by
      cases e : memory? o.module with
      | none => simp [wideMemory, e] at w
      | some y => exact ⟨y, rfl⟩
    simp only [Context.base, memories_of hy] at hx
    cases hx
    simpa [wideMemory, hy] using w

theorem Same.from_ {code start input fixups output values} (h : Same code start input fixups output values) : ∀ p ∈ values, p.1 ∈ fixups := by
  induction h with
  | rest | room => intro p m; cases m
  | field _ _ _ _ _ _ ih =>
    intro p m
    rcases List.mem_cons.mp m with rfl | m
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih p m)

/-- **A kept function stays valid.** Its body in the module is the one in its object file with the fields filled in as the stage `Code` asks. -/
theorem kept_valid {l : Link} {im : Image} {out : Module} {f k : Nat} {o : ObjectFile} {g h : Function} {fixups : List Fixup} {type body c d}
    (st : Stands l im out) (agree : Agrees l im out f o g.body fixups) (ho : l.files[f]? = some o)
    (valid : g.Valid ((linked o.module).context c)) (rel : related o g.body fixups = true) (ht : typeAt o.module g.type = some type)
    (hh : defined? out isFunc out.functions k = some h) (at_ : functionAt out k = some (type, body))
    (contents : l.Contents out im true f 0 g.body.toList fixups body) : h.Valid (out.context d) := by
  obtain ⟨vals, same, filled⟩ := contents
  have claims : ∀ p ∈ vals, ∃ c format role, field? p.1.kind = some (format, role) ∧ l.claim im f none p.1 = .ok c ∧
      c.Holds out im format.bits p.2 := fun p m =>
    have ⟨c, format, role, known, claim, fills⟩ := filled p m
    ⟨c, format, role, known, claim, fills.1⟩
  obtain ⟨_, flat, h', hh', th, rfl⟩ := functionAt_type (c := d) at_
  cases hh.symm.trans hh'
  obtain ⟨t, locals, code, tt, dec, within, typed⟩ := valid
  obtain ⟨code', r, dec', moved, flatLocals⟩ : ∃ c' r, decodeBody h.body = .ok (locals, c'.then (roomCode r)) ∧
      code.Moved ((linked o.module).context c).base (out.context d).base c' ∧ locals.all ValType.flat = true := by
    rcases agree.plain with rel | plain
    · exact body_moved rel same (kept_renumbers st agree ho (fun h => by cases h) same.from_ claims) dec
    · exact body_moved rel same (kept_renumbers st agree ho (fun _ => plain) same.from_ claims) dec
  have tt' : t = type := by
    have := (Context.flatAt_some ((typeAt_flat (m := linked o.module) (c := c)).symm.trans ht)).1
    exact Option.some.inj (tt.symm.trans this)
  subst tt'
  have ht' := (Context.flatAt_some ((typeAt_flat (c := d)).symm.trans th)).1
  have flats := FuncType.flat_iff.mp flat
  refine ⟨t, locals, _, ht', dec', ?_, ?_⟩
  · rw [Array.all_eq_true_iff_forall_mem] at flatLocals ⊢
    intro x m
    have := flatLocals x m
    cases x <;> simp_all [ValType.within, ValType.flat]
    omega
  · refine Typed.then (fun _ _ fit => room_idle fit) (Typed.moved
      (C := Context.enter {(linked o.module).context c with locals := t.params.toArray ++ locals, results := t.results} t.results)
      (D := Context.enter {out.context d with locals := t.params.toArray ++ locals, results := t.results} t.results) ?_ moved flats.2 .nil typed)
    refine Around.enter ⟨rfl, rfl, rfl, ?_, by simp [Module.context], flats.2⟩ flats.2
    intro x m
    simp only [Array.mem_append, List.mem_toArray] at m
    rcases m with m | m
    · exact List.all_eq_true.mp flats.1 x m
    · exact Array.all_eq_true_iff_forall_mem.mp flatLocals x m

end WasmLink.Meaning
