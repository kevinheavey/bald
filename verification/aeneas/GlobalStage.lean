import GlobalValues
import BaldStageSpots
import LinkReferenceCommanded
import LinkReferenceNamedValues

/-! What `resolve_general` gives each global, in the terms of stage 85. The two
translations have types of their own for the same Rust enum. -/
open Aeneas Aeneas.Std Result
namespace GlobalStage
open LinkObjects LinkPlan LinkReference
open BaldStage (Addresses Target Demand Match Binding Parsed Bound Sited Scanned SameUse Sections Merged Plan
  Arranged Numbered)
open LinkReference.Spared (Unplaced)

abbrev Bound' := bald_output_apply_types.bald_resolve_types.Definition
abbrev Given := bald_layout_assign_values.bald_resolve_types.Definition

/-- The same definition in both translations. Only shared objects give the kind that is
left out, and a static link has none. -/
inductive Same : Bound' → Given → Prop
  | placed {s t} : s.file.val = t.file.val → s.sym.val = t.sym.val → Same (.Section s) (.Section t)
  | common {size align} : Same (.Common size align) (.Common size align)
  | absolute {value size kind named} : Same (.Absolute value size kind named) (.Absolute value size kind named)
  | linker : Same .LinkerDefined .LinkerDefined
  | weak : Same .WeakUndef .WeakUndef
  | deferred : Same .DeferredUndef .DeferredUndef
  | discarded {size} : Same (.DiscardedCommon size) (.DiscardedCommon size)

variable {σ τ : Type} [bald_output_apply_types.Foreign σ] [bald_layout_assign_values.Foreign τ] [bald_layout_assign_values.Calls τ]
  {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} {t : Target} {a : Addresses}
  {c : GlobalValues.Context τ}

/-- What `collect_global_records` does if it returns no error: it calls `resolve_general` once for each global that section GC
did not sweep, with the global's old value. A swept global keeps this. `control/GlobalRecordInputs.lean` checks the compiled loop. -/
def Driven (c : GlobalValues.Context τ) (swept : Nat → Bool) (gs : List (GlobalValues.Name τ))
    (olds news : List bald_layout_assign_values.bald_input_types.SymbolValue) : Prop :=
  news.length = olds.length ∧ ∀ (n : Std.Usize) g old, gs[n.val]? = some g → olds[n.val]? = some old →
    ∃ v, news[n.val]? = some v ∧ if swept n.val then v = old else GlobalValues.Gives c n g old v

/-- Each symbol of a file has the value that `resolve_general` gave its global, unless the global is swept. -/
structure Assigned (us : List (Parsed σ)) (b : Binding σ) (q : Sections) (a : Addresses) (c : GlobalValues.Context τ)
    (swept : Nat → Bool) : Prop where
  arch : c.prep.arch = .X86_64
  value : ∀ file sym g, b.of us file sym = some g → ∃ n h old v, b.globals[n.val]? = some g ∧ Same g.def h.def ∧
    (swept n.val = false → GlobalValues.Gives c n h old v) ∧ a.values file sym = v.val ∧
    -- Before this step a COMMON symbol has the address of its row (`assign_values`).
    ∀ id k off, id.val = n.val → (id,k,off) ∈ q.commons → ∃ o, a.outputs[k]? = some o ∧ old.val = o.addr.val + off

/-- The global of a symbol has a number. -/
private theorem place_of {us : List (Parsed σ)} {b : Binding σ} {file sym g} (found : b.of us file sym = some g) :
    ∃ n : Nat, b.globals[n]? = some g := by
  unfold Binding.of at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
  obtain ⟨u,-,found⟩ := found
  split at found
  · cases found
  · simp only [Option.bind_eq_some_iff] at found
    obtain ⟨_,-,k,-,at_⟩ := found
    exact ⟨_,at_⟩

/-- `SymbolLayout::values` finds the value of a name by the number of its global, like `Binding.of` the global itself. -/
theorem assigned {us : List (Parsed σ)} {b : Binding σ} {q : Sections} {swept : Nat → Bool} {gs : List (GlobalValues.Name τ)}
    {olds news : List bald_layout_assign_values.bald_input_types.SymbolValue} (arch : c.prep.arch = .X86_64)
    (driven : Driven c swept gs olds news) (alike : List.Forall₂ (fun g h => Same g.def h.def) b.globals gs)
    (long : gs.length ≤ olds.length) (fits : gs.length ≤ Std.Usize.max)
    (taken : ∀ file sym (n : Nat) g v, b.of us file sym = some g → b.globals[n]? = some g → news[n]? = some v →
      a.values file sym = v.val)
    (commons : ∀ (n : Nat) old, olds[n]? = some old → ∀ id k off, id.val = n → (id,k,off) ∈ q.commons →
      ∃ o, a.outputs[k]? = some o ∧ old.val = o.addr.val + off) : Assigned us b q a c swept := by
  refine ⟨arch,fun file sym g found => ?_⟩
  obtain ⟨n,at_⟩ := place_of found
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have lt' : n < gs.length := alike.length_eq ▸ lt
  obtain ⟨m,rfl⟩ : ∃ m : Std.Usize, m.val = n := ⟨UScalar.ofNatCore n (by scalar_tac),by simp⟩
  have same := (List.forall₂_iff_get.mp alike).2 m.val lt lt'
  have here := List.getElem?_eq_getElem lt'
  have old := List.getElem?_eq_getElem (show m.val < olds.length by omega)
  obtain ⟨v,new,run⟩ := driven.2 m _ _ here old
  refine ⟨m,_,_,v,at_,?_,fun live => by simpa [live] using run,taken file sym _ g v found at_ new,fun id k off is => commons _ _ old id k off is⟩
  obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp at_
  simpa [eq] using same

/-- Section GC sweeps no global that the program uses. Its definition lies in a section that is kept (stage 82). -/
def Live (us : List (Parsed σ)) (b : Binding σ) (swept : Nat → Bool) (file sym : Nat) : Prop :=
  ∀ (n : Nat) g, b.of us file sym = some g → b.globals[n]? = some g → swept n = false

/-- Every name has one global, and the symbols of a file have the global of their name. -/
structure Interned (d : Demand) (raw : List ByteArray) (us : List (Parsed σ)) (m : Match) (b : Binding σ) : Prop where
  once : ∀ (j k : Nat) g h x y, b.globals[j]? = some g → b.globals[k]? = some h →
    bald_output_apply_types.bald_resolve_types.Global.impl.name g = ok x →
    bald_output_apply_types.bald_resolve_types.Global.impl.name h = ok y → x.val.map (·.val) = y.val.map (·.val) → j = k
  spelt : ∀ file sym s g, SameUse d raw m file sym s → s.binding ≠ 0 → b.of us file sym = some g →
    ∃ x, bald_output_apply_types.bald_resolve_types.Global.impl.name g = ok x ∧ x.val.map (·.val) = s.name

/-- What decoding the files says about COMMON symbols (`Targets.common_named` and `Targets.common_writable`). -/
structure Commons (i : LinkResolve.Input) (ps : List Part) (t : Target) : Prop where
  named : ∀ k c, oracle i k = some c → c.sectionId % LinkIndex.stride = LinkIndex.inputCommon →
    c.sectionId = LinkIndex.inputCommon + LinkIndex.stride * k
  writable : ∀ p ∈ ps, p.block.id % LinkIndex.stride = LinkIndex.inputCommon → p.flags &&& 3 = 3
  constants : ∀ id ∈ t.job.absoluteIds, id % LinkIndex.stride ≠ LinkIndex.inputCommon

theorem commons_of {opt i ps} (decoded : BaldStage.Decoded d opt i ps) (selects : BaldStage.Selects d t) : Commons i ps t := by
  obtain ⟨ms,ys,_,ok⟩ := decoded
  have static : Targets.Static d.reading := by unfold Equivalence.Demand.reading; cases d.mode <;> simp [Targets.Static]
  refine ⟨fun k c win => Targets.common_named static ok win,fun p mem => Targets.common_writable static ok mem,
    fun id mem => ?_⟩
  rcases BaldStage.constant_ids selects id mem with rfl | is
  · decide
  · rw [is]; decide

theorem small {file sym s} (use : SameUse d raw m file sym s) : ∀ x ∈ s.name, x < 256 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,read,_,row⟩ := use.intro
  obtain ⟨_,_,_,_,_,_,_,_,small⟩ := (tables read).symbol row
  exact small

/-- The field `missing` of `Addressed`. Bald defines only names that the reference would not
take as zero. -/
theorem missing {opt i ps} (bound : Bound d raw us m b opt i ps) (input : t.job.source.input = i) (sited : Sited t)
    (scanned : Scanned t) {q : Sections} {swept : Nat → Bool} (assigned : Assigned us b q a c swept)
    (live : ∀ file sym s, SameUse d raw m file sym s → s.binding ≠ 0 → t.Uses s.name → Live us b swept file sym)
    (own : ∀ file sym s g, SameUse d raw m file sym s → b.of us file sym = some g → g.def = .LinkerDefined →
      LinkReserved.ordinary s.name = false) :
    ∀ file sym s, SameUse d raw m file sym s → s.binding ≠ 0 → t.Uses s.name →
      oracle t.job.source.input (key s.name) = none → a.values file sym = 0 := by
  subst input
  intro file sym s use global uses none_
  obtain ⟨g,found,same⟩ := bound.names file sym s use global
  rcases same with same | ⟨_,some_,_⟩
  case inr => rw [none_] at some_; cases some_
  obtain ⟨n,h,old,v,at_,kinds,gives,value,_⟩ := assigned.value file sym g found
  replace gives := gives (live file sym s use global uses _ g found at_)
  rw [value]
  generalize gd : g.def = gk at kinds same
  generalize hd : h.def = hk at kinds
  cases kinds with
  | placed => obtain ⟨_,some_,_⟩ := same; rw [none_] at some_; cases some_
  | common => obtain ⟨_,some_,_⟩ := same; rw [none_] at some_; cases some_
  | absolute => obtain ⟨_,some_,_⟩ := same; rw [none_] at some_; cases some_
  | linker =>
    have := scanned.ordinary sited (small use) uses none_
    rw [own file sym s g use found gd] at this
    cases this
  | weak => exact GlobalValues.weak hd assigned.arch gives
  | deferred => exact GlobalValues.gone (.inl hd) gives
  | discarded => exact GlobalValues.gone (.inr ⟨_,hd⟩) gives

/-- The tables lead from a definition to its symbol and the place of its section, and `section_sym_value` makes `x` of these.
`SymbolStage.whole_of_spots` and `entry_of_tables` prove the last part about the same function in another translation. -/
structure Seen (c : GlobalValues.Context τ) (id : bald_layout_assign_values.bald_input_types.InputSymbolId) (x : Nat) : Prop where
  intro : ∃ file sym row placed, Slice.index_usize c.files (UScalar.cast .Usize id.file) = ok file ∧
    Slice.index_usize file.symbols (UScalar.cast .Usize id.sym) = ok sym ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice bald_layout_assign_values.bald_layout_placement.Placement))
      c.layout.sections.placements (UScalar.cast .Usize id.file) = ok row ∧
    bald_layout_assign_values.placed_section file id row = ok placed ∧
    -- The section is not dropped and holds no unwind records, and the symbol is no IFUNC.
    (∀ s p, placed = some (s,p) → p.out_sec ≠ (0#u32 : Std.U32) ∧ p.out_sec ≠ (1#u32 : Std.U32)) ∧ sym.st_info &&& 15#u8 ≠ 10#u8 ∧
    ∃ w : Std.U64, w.val = x ∧ ∀ merge,
      bald_layout_assign_values.bald_layout_placement.merge.MergeRows.Insts.CoreOpsDerefDerefSliceFragMap.deref c.layout.sections.merge =
        ok merge →
      bald_layout_assign_values.bald_layout_assign_symbols.section_sym_value file id placed
        (alloc.vec.Vec.deref c.layout.sections.outsecs) merge c.deletions = ok (.Ok w)

/-- A definition in a section gets the address that the tables give it. -/
theorem seen {id x} (s : Seen c id x) {n h old v} (kind : h.def = .Section id) (run : GlobalValues.Gives c n h old v) : v.val = x := by
  obtain ⟨_,_,_,_,here,symbol,rows,place,kept,plain,w,rfl,value⟩ := s.intro
  rw [GlobalValues.defined kind here symbol rows place kept plain value run]

/-- What the other parts of stage 85 say about definitions that lie in a section, and about Bald's own names. -/
structure Located (us : List (Parsed σ)) (b : Binding σ) (a : Addresses) (c : GlobalValues.Context τ) (d : Demand)
    (raw : List ByteArray) (m : Match) (t : Target) (g : Plan) (i : LinkResolve.Input) : Prop where
  /-- Stages 83 and 84 say what the tables hold. -/
  sections : ∀ file sym s u def_, SameUse d raw m file sym s → b.of us file sym = some u → oracle i (key s.name) = some def_ →
    ∀ id, Same u.def (.Section id) → ∀ x, g.address (g.layout a t) def_ = some x → Seen c id x
  /-- The program is the one whose own names have the values that Bald gives them. This is about names in use: if only dead code
  names `__start_x`, the reference makes it zero and Bald the address of the section x. -/
  chosen : ∀ file sym s u def_, SameUse d raw m file sym s → t.Uses s.name → b.of us file sym = some u → u.def = .LinkerDefined →
    oracle i (key s.name) = some def_ → a.values file sym = def_.value

/-- The names of `opt` in use that Bald defines itself have the values that Bald gives them (`valued`). -/
def Valued (d : Demand) (raw : List ByteArray) (us : List (Parsed σ)) (m : Match) (b : Binding σ) (a : Addresses)
    (opt : LinkObjects.LinkOptions) (used : List Nat → Prop) : Prop :=
  ∀ file sym s u, SameUse d raw m file sym s → used s.name → b.of us file sym = some u → u.def = .LinkerDefined →
    ∀ x ∈ opt.definitions, x.name.bytes = s.name → x.value = a.values file sym

/-- **The field `chosen` of `Located`.** The reference has no other definition of a name that Bald defines itself: it takes
the value of the option, as for `--defsym`. -/
theorem chosen {opt i ps} {used : List Nat → Prop} (decoded : BaldStage.Decoded d opt i ps) (supplied : ∀ n, used n → b.Own n → (oracle i (key n)).isSome → ∃ x ∈ opt.definitions, x.name.bytes = n)
    (simple : ∀ o ∈ LinkResolve.select i, o.linkonce.entries = []) (once : (opt.definitions.map (·.name.bytes)).Nodup)
    (names : Interned d raw us m b) (local_ : ∀ file sym s u, SameUse d raw m file sym s → b.of us file sym = some u → s.binding ≠ 0)
    (valued : Valued d raw us m b a opt used) :
    ∀ file sym s u def_, SameUse d raw m file sym s → used s.name → b.of us file sym = some u → u.def = .LinkerDefined →
      oracle i (key s.name) = some def_ → a.values file sym = def_.value := by
  intro file sym s u def_ use needed found made win
  obtain ⟨ms,ys,-,read⟩ := decoded
  obtain ⟨x,called,letters⟩ := names.spelt file sym s u use (local_ file sym s u use found) found
  obtain ⟨n,here⟩ := place_of found
  obtain ⟨y,all,same⟩ := supplied s.name needed ⟨u,List.mem_of_getElem? here,made,x,called,letters.symm⟩ (by rw [win]; rfl)
  have static : Targets.Static d.reading := by unfold Equivalence.Demand.reading; cases d.mode <;> simp [Targets.Static]
  have := Targets.commanded static read simple all once (LinkObjects.external_key y.name.small y.name.named)
  rw [same,win] at this
  cases this
  exact (valued file sym s u use needed found made y all same).symm

/-- A choice of the reference stays one with the values that Bald gives its own names (`Named.Resolves.revalue`), so the
reference can end up with them. `v` has these values, and leaves those of the command line alone. -/
theorem valued {c : Named.Choice} {v : Nat → Nat} {place : Nat → Nat} {used : List Nat → Prop} (leaves : Named.Leaves v d.request c)
    (own : ∀ file sym s u, SameUse d raw m file sym s → used s.name → b.of us file sym = some u → u.def = .LinkerDefined → v (key s.name) = a.values file sym) :
    Valued d raw us m b a ((c.give v place).request d.request).options used := by
  intro file sym s u use needed found made x mem same
  rw [Named.definitions_request leaves] at mem
  obtain ⟨y,-,rfl⟩ := List.mem_map.mp mem
  have same : y.name.bytes = s.name := same
  show v (key y.name.bytes) = _
  rw [same]
  exact own file sym s u use needed found made

/-- There are such values, since each name has one global, and no name in use is both one of Bald's own and one of the command line. -/
theorem values_exist {used : List Nat → Prop} (names : Interned d raw us m b) {c : Named.Choice} {news : List bald_layout_assign_values.bald_input_types.SymbolValue}
    (finished : b.globals.length ≤ news.length)
    (taken : ∀ file sym (n : Nat) g v, b.of us file sym = some g → b.globals[n]? = some g → news[n]? = some v → a.values file sym = v.val)
    (local_ : ∀ file sym s u, SameUse d raw m file sym s → b.of us file sym = some u → s.binding ≠ 0)
    (once : ((c.request d.request).options.definitions.map (·.name.bytes)).Nodup)
    (bounded : ∀ x ∈ (c.request d.request).options.definitions, x.value < 2^64)
    (apart : ∀ x ∈ d.request.options.definitions ++ ((if c.dynamic then [WeakDynamic.zero] else []) ++ c.omitted.map SectionBounds.dormant),
      used x.name.bytes → ¬b.Own x.name.bytes) :
    ∃ v, Named.Leaves v d.request c ∧ (∀ k, v k < 2^64) ∧
      ∀ file sym s u, SameUse d raw m file sym s → used s.name → b.of us file sym = some u → u.def = .LinkerDefined → v (key s.name) = a.values file sym := by
  classical
  -- What a name has to have: the value of the command line, or the one of a symbol.
  let fixed := d.request.options.definitions ++ ((if c.dynamic then [WeakDynamic.zero] else []) ++ c.omitted.map SectionBounds.dormant)
  let Has (k n : Nat) : Prop := (∃ x ∈ fixed, key x.name.bytes = k ∧ x.value = n) ∨
    ∃ file sym s u, SameUse d raw m file sym s ∧ used s.name ∧ b.of us file sym = some u ∧ u.def = .LinkerDefined ∧ key s.name = k ∧ a.values file sym = n
  have sub : List.Sublist fixed (c.request d.request).options.definitions := by
    rw [Named.Choice.definitions,Named.Choice.added]
    refine List.Sublist.append (.refl _) ?_
    rw [List.append_assoc,List.append_assoc]
    exact List.Sublist.append (.refl _) (List.sublist_append_left _ _)
  have owned {file sym s u} (use : SameUse d raw m file sym s) (found : b.of us file sym = some u) (made : u.def = .LinkerDefined) :
      b.Own s.name := by
    obtain ⟨x,called,letters⟩ := names.spelt file sym s u use (local_ file sym s u use found) found
    obtain ⟨n,here⟩ := place_of found
    exact ⟨u,List.mem_of_getElem? here,made,x,called,letters.symm⟩
  have one {k n n'} (h : Has k n) (h' : Has k n') : n = n' := by
    rcases h with ⟨x,mx,ex,rfl⟩ | ⟨file,sym,s,u,use,needed,found,made,ek,rfl⟩ <;> rcases h' with ⟨y,my,ey,rfl⟩ | ⟨file',sym',s',u',use',needed',found',made',ek',rfl⟩
    · have same : x.name.bytes = y.name.bytes := key_unique x.name.small y.name.small (ex.trans ey.symm)
      rw [List.nodup_map_iff_inj_on (List.Nodup.of_map _ once)] at once
      rw [once x (sub.subset mx) y (sub.subset my) same]
    · have same : x.name.bytes = s'.name := key_unique x.name.small (small use') (ex.trans ek'.symm)
      exact absurd (same ▸ owned use' found' made') (apart x mx (same ▸ needed'))
    · have same : y.name.bytes = s.name := key_unique y.name.small (small use) (ey.trans ek.symm)
      exact absurd (same ▸ owned use found made) (apart y my (same ▸ needed))
    · have same : s.name = s'.name := key_unique (small use) (small use') (ek.trans ek'.symm)
      obtain ⟨x,called,letters⟩ := names.spelt file sym s u use (local_ file sym s u use found) found
      obtain ⟨x',called',letters'⟩ := names.spelt file' sym' s' u' use' (local_ file' sym' s' u' use' found') found'
      obtain ⟨n,here⟩ := place_of found
      obtain ⟨n',here'⟩ := place_of found'
      obtain rfl := names.once _ _ _ _ _ _ here here' called called' (by rw [letters,letters',same])
      obtain rfl := Option.some.inj (here.symm.trans here')
      have lt := (List.getElem?_eq_some_iff.mp here).1
      have new := List.getElem?_eq_getElem (show n < news.length by omega)
      rw [taken _ _ n u _ found here new,taken _ _ n u _ found' here new]
  have least {k n} (h : Has k n) : n < 2^64 := by
    rcases h with ⟨x,mx,-,rfl⟩ | ⟨file,sym,s,u,-,-,found,-,-,rfl⟩
    · exact bounded x (sub.subset mx)
    · obtain ⟨n,here⟩ := place_of found
      have lt := (List.getElem?_eq_some_iff.mp here).1
      have new := List.getElem?_eq_getElem (show n < news.length by omega)
      rw [taken _ _ n u _ found here new]
      exact UScalar.hBounds _
  let v (k : Nat) : Nat := if h : ∃ n, Has k n then h.choose else 0
  have get {k n} (h : Has k n) : v k = n := by
    have some_ : ∃ n, Has k n := ⟨n,h⟩
    show (if h : ∃ n, Has k n then h.choose else 0) = n
    rw [dite_eq_left some_]
    exact one some_.choose_spec h
  refine ⟨v,fun x mx => get (.inl ⟨x,mx,rfl,rfl⟩),fun k => ?_,fun file sym s u use needed found made =>
    get (.inr ⟨file,sym,s,u,use,needed,found,made,rfl,rfl⟩)⟩
  by_cases h : ∃ n, Has k n
  · obtain ⟨n,h⟩ := h
    rw [get h]
    exact least h
  · show (if h : ∃ n, Has k n then h.choose else 0) < _
    rw [dite_eq_right h]
    decide

/-- A COMMON symbol that the program uses lies in the row that Bald has for its name. -/
theorem common_row {d : Demand} {sizes i ps} {q : Sections} {g : Plan} {us : List (Parsed σ)} (input : t.job.source.input = i)
    (arranged : Arranged d sizes q m b t g) (merged : Merged q m b t g)
    (numbered : Numbered q m b i) (inside : ∀ p ∈ t.job.parts ++ t.tls, p ∈ ps) (names : Interned d raw us m b)
    (known : Commons i ps t) {file sym s} (use : SameUse d raw m file sym s) (global : s.binding ≠ 0)
    {n : Nat} {u} (found : b.of us file sym = some u) (here : b.globals[n]? = some u) {def_} (win : oracle i (key s.name) = some def_)
    (has_ : t.Has def_) (own : def_.sectionId = LinkIndex.inputCommon + LinkIndex.stride * key s.name) :
    ∃ p ∈ g.parts t, p.block.id = def_.sectionId ∧ Entities.divided g.entries def_.sectionId = false ∧
      ∃ id, id.val = n ∧ (id,(g.place def_.sectionId).1,(g.place def_.sectionId).2) ∈ q.commons := by
  subst input
  have common : def_.sectionId % LinkIndex.stride = LinkIndex.inputCommon := by
    rw [own]
    exact (LinkIndex.split (by decide)).2
  obtain ⟨p,mp,id⟩ := has_.resolve_right fun out => known.constants _ out common
  have whole : ∀ e ∈ g.entries, e.owner ≠ p.block.id := merged.whole fun x mx eq => by
    rw [known.writable x (inside x (List.mem_append_left _ mx)) (by rw [eq,id,common])]
    decide
  have alone := merged.alone mp whole
  obtain ⟨x,mx,same⟩ := BaldStage.whole_part mp whole
  refine ⟨x,mx,same.trans id,List.any_eq_false.mpr fun e me => by simpa [← id] using whole e me,?_⟩
  obtain ⟨j,v,spelt,c,row,there,called,win',eq⟩ := (arranged.spots x mx fun ⟨e,me,eq⟩ => alone e me (eq.trans same)).of_common numbered
    (fun e me eq => alone e me (eq.trans same)) (by rw [same,id,common]; decide)
  rw [same,id] at row eq
  refine ⟨j,?_,row⟩
  obtain ⟨y,named,letters⟩ := names.spelt file sym s u use global found
  refine names.once _ _ _ _ _ _ there here called named ?_
  have number := known.named _ _ win' (eq ▸ common)
  rw [eq,own] at number
  rw [letters]
  refine (key_unique (small use) ?_ ?_).symm
  · intro z mz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp mz
    exact w.hBounds
  · unfold LinkIndex.stride at number
    omega

/-- A symbol whose definition has a place gets the address of the definition. -/
theorem value {opt i ps sizes} {q : Sections} {g : Plan} (bound : Bound d raw us m b opt i ps) (input : t.job.source.input = i)
    (selects : BaldStage.Selects d t) (decoded : BaldStage.Decoded d opt i ps) (scanned : Scanned t)
    (arranged : Arranged d sizes q m b t g) (merged : Merged q m b t g) (numbered : Numbered q m b i)
    (inside : ∀ p ∈ t.job.parts ++ t.tls, p ∈ ps) (names : Interned d raw us m b) {swept : Nat → Bool}
    (assigned : Assigned us b q a c swept) (located : Located us b a c d raw m t g i) {file sym s} (use : SameUse d raw m file sym s) (global : s.binding ≠ 0) {def_}
    (win : oracle t.job.source.input (key s.name) = some def_) (has_ : t.Has def_) {x}
    (live : Live us b swept file sym)
    (needed : t.Uses s.name ∨ ∃ p ∈ ps, p.block.id = def_.sectionId) (gives : g.address (g.layout a t) def_ = some x) : a.values file sym = x := by
  subst input
  have sited := BaldStage.sited selects
  have known := commons_of decoded selects
  obtain ⟨u,found,same⟩ := bound.names file sym s use global
  rcases same with same | ⟨_,some_,lost,_⟩
  case inr => exact absurd (Option.some.inj (some_.symm.trans win) ▸ lost) (BaldStage.has_place selects decoded rfl inside has_ win)
  -- A definition outside of all parts is a constant.
  have constant (none_ : ∀ p ∈ ps, p.block.id ≠ def_.sectionId) : x = def_.value := by
    rcases has_ with ⟨p,mp,own⟩ | outside
    · exact absurd own (none_ p (inside p mp))
    · exact BaldStage.address_constant sited scanned merged outside gives
  obtain ⟨n,h,old,v,here,kinds,runs,value,row⟩ := assigned.value file sym u found
  replace runs := runs (live _ u found here)
  generalize gd : u.def = gk at kinds same
  generalize hd : h.def = hk at kinds
  cases kinds with
  | @placed _ id one two =>
    rw [value]
    exact seen (located.sections file sym s u def_ use found win id (by rw [gd]; exact .placed one two) x gives) hd runs
  | common =>
    rw [value,GlobalValues.common hd runs]
    obtain ⟨_,some_,zero,_,number,_⟩ := same
    obtain rfl := Option.some.inj (some_.symm.trans win)
    obtain ⟨p,mp,own,whole,id,eq,mem⟩ := common_row (us := us) rfl arranged merged numbered inside names known use global
      found here win has_ number
    obtain ⟨o,here,is⟩ := row id _ _ eq mem
    unfold Plan.address at gives
    rw [whole] at gives
    simp only [Bool.false_eq_true,ite_false] at gives
    split at gives
    · rw [← Option.some.inj gives,LinkPlan.target,← own,BaldStage.at_part merged mp,zero,is]
      unfold Plan.base
      rw [own,here]
      rfl
    · cases gives
  | absolute =>
    obtain ⟨_,some_,is,none_⟩ := same
    obtain rfl := Option.some.inj (some_.symm.trans win)
    rw [value,GlobalValues.absolute hd runs,constant none_,is]
  | linker =>
    rw [constant (same _ win)]
    rcases needed with needed | ⟨p,mp,own⟩
    · exact located.chosen file sym s u def_ use needed found gd win
    · exact absurd own (same _ win p mp)
  | weak =>
    obtain ⟨zero,none_⟩ := same _ win
    rw [value,constant none_,zero]
    exact GlobalValues.weak hd assigned.arch runs
  | deferred =>
    obtain ⟨zero,none_⟩ := same _ win
    rw [value,constant none_,zero]
    exact GlobalValues.gone (.inl hd) runs
  | discarded =>
    obtain ⟨zero,none_⟩ := same _ win
    rw [value,constant none_,zero]
    exact GlobalValues.gone (.inr ⟨_,hd⟩) runs

/-- The field `values` of `Addressed` for names. -/
theorem values {opt i ps sizes} {q : Sections} {g : Plan} (bound : Bound d raw us m b opt i ps) (input : t.job.source.input = i)
    (selects : BaldStage.Selects d t) (decoded : BaldStage.Decoded d opt i ps) (scanned : Scanned t)
    (arranged : Arranged d sizes q m b t g) (merged : Merged q m b t g) (numbered : Numbered q m b i)
    (inside : ∀ p ∈ t.job.parts ++ t.tls, p ∈ ps) (names : Interned d raw us m b) {swept : Nat → Bool}
    (assigned : Assigned us b q a c swept) (located : Located us b a c d raw m t g i)
    (live : ∀ file sym s, SameUse d raw m file sym s → s.binding ≠ 0 → t.Uses s.name → Live us b swept file sym) :
    ∀ file sym s, SameUse d raw m file sym s → s.binding ≠ 0 → t.Uses s.name → ∀ def_,
      oracle t.job.source.input (key s.name) = some def_ → ∀ x, g.address (g.layout a t) def_ = some x →
        a.values file sym = x := fun _ _ _ use global uses _ win _ gives =>
  value bound input selects decoded scanned arranged merged numbered inside names assigned located use global win
    (scanned.placed (BaldStage.sited selects) uses win) (live _ _ _ use global uses) (.inl uses) gives

/-- `finish` looks up the name of the entry (`lookup_idx`) and takes the final value of the global that it finds. If that global has a
definition of its own, this is where the program starts (`FinishEntry.own` and `FinishEntry.started`). -/
def Entered (b : Binding σ) (a : Addresses) (news : List bald_layout_assign_values.bald_input_types.SymbolValue) (spelling : List Nat) : Prop :=
  ∃ (n : Nat) (g : bald_output_apply_types.bald_resolve_types.Global (σ := σ)) (v : bald_layout_assign_values.bald_input_types.SymbolValue),
    b.globals[n]? = some g ∧ news[n]? = some v ∧
    (∃ x, bald_output_apply_types.bald_resolve_types.Global.impl.name g = ok x ∧ x.val.map (·.val) = spelling) ∧
    (g.def ≠ .WeakUndef → g.def ≠ .DeferredUndef → (∀ s t n w, g.def ≠ .Dynamic s t n w) → a.entry = v.val)

/-- The program starts at the value of the entry symbol in any file that names it. An input section holds its definition. -/
theorem taken {opt i ps} (bound : Bound d raw us m b opt i ps) (names : Interned d raw us m b)
    {news : List bald_layout_assign_values.bald_input_types.SymbolValue} {spelling : List Nat} (entered : Entered b a news spelling)
    (values : ∀ file sym (n : Nat) g v, b.of us file sym = some g → b.globals[n]? = some g → news[n]? = some v →
      a.values file sym = v.val)
    {file sym s} (use : SameUse d raw m file sym s) (global : s.binding ≠ 0) (named : s.name = spelling)
    {def_} (win : oracle i (key s.name) = some def_) {p : Part} (mp : p ∈ ps) (own : p.block.id = def_.sectionId)
    (kept : ¬Unplaced i ps def_) : a.entry = a.values file sym := by
  obtain ⟨u,found,same⟩ := bound.names file sym s use global
  rcases same with same | ⟨_,some_,lost,_⟩
  case inr => exact absurd (Option.some.inj (some_.symm.trans win) ▸ lost) kept
  obtain ⟨k,here⟩ := place_of found
  obtain ⟨n,g,v,there,new,⟨x,called,letters⟩,start⟩ := entered
  obtain ⟨y,called',letters'⟩ := names.spelt file sym s u use global found
  obtain rfl := names.once _ _ _ _ _ _ there here called called' (by rw [letters,letters',named])
  obtain rfl := Option.some.inj (there.symm.trans here)
  rw [values file sym n g v found there new]
  refine start (fun h => ?_) (fun h => ?_) fun _ _ _ _ h => ?_ <;>
    (rw [h] at same; exact (same _ win).2 p mp own)

/-- **The field `entry` of `Addressed`.** `finish` takes the value of the global that `resolution` has for the name of the
entry, which some input file defines. The definition lies in code that is not merged. -/
theorem entry {opt i ps sizes} {q : Sections} {g : Plan} (bound : Bound d raw us m b opt i ps) (input : t.job.source.input = i)
    (selects : BaldStage.Selects d t) (decoded : BaldStage.Decoded d opt i ps) (scanned : Scanned t)
    (arranged : Arranged d sizes q m b t g) (merged : Merged q m b t g) (numbered : Numbered q m b i)
    (inside : ∀ p ∈ t.job.parts ++ t.tls, p ∈ ps) (names : Interned d raw us m b) {swept : Nat → Bool}
    (assigned : Assigned us b q a c swept) (located : Located us b a c d raw m t g i) (start : (LinkResolve.winners i).find (key opt.start.bytes) = some t.job.start)
    {file sym s} (use : SameUse d raw m file sym s) (global : s.binding ≠ 0) (named : s.name = opt.start.bytes)
    (live : Live us b swept file sym)
    (taken : a.entry = a.values file sym) {p : Part} (mp : p ∈ t.job.parts) (own : p.block.id = t.job.start.sectionId)
    (whole : ∀ e ∈ g.entries, e.owner ≠ p.block.id) : a.entry = target (g.layout a t) (g.cut t).start := by
  subst input
  have win : oracle t.job.source.input (key s.name) = some t.job.start := by
    rw [named,← start]
    exact (congrFun (lookup_oracle _) _).symm
  have all := List.mem_append_left t.tls mp
  obtain ⟨x,mx,id⟩ := BaldStage.whole_part all whole
  rw [taken,(BaldStage.cut_options g t).2]
  refine value bound rfl selects decoded scanned arranged merged numbered inside names assigned located use global win
    (.inl ⟨p,all,own⟩) live (.inr ⟨p,inside p all,own⟩) ?_
  unfold Plan.address
  rw [show Entities.divided g.entries t.job.start.sectionId = false from
    List.any_eq_false.mpr fun e me => by simpa [← own] using whole e me]
  rw [ite_eq_right (by simp),ite_eq_left]
  refine List.any_eq_true.mpr ⟨g.base a x,List.mem_append_left _ (List.mem_map_of_mem mx),?_⟩
  rw [BaldStage.base_id,id,own]
  exact beq_self_eq_true _

#print axioms assigned
#print axioms commons_of
#print axioms common_row
#print axioms missing
#print axioms seen
#print axioms chosen
#print axioms valued
#print axioms values_exist
#print axioms value
#print axioms values
#print axioms taken
#print axioms entry
end GlobalStage
