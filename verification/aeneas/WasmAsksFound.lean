import WasmAsks
import WasmRun

/-! Which addresses Bald lets live code and data ask for. If `unknown_addresses`, `words_in_code` and `from_loader` find nothing wrong, then
each relocation is one that the output can hold. What a symbol is comes from the caller. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_asks
namespace WasmAsksFound
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ]
open WasmRun

abbrev Reloc := bald_wasm_object.object.Reloc
abbrev Row := Std.Usize × Std.Usize

/-- A record of either width, as `decode` returns it. -/
def wide (c : bald_wasm_object.object.relocations.Compact) : Reloc :=
  ⟨c.kind, UScalar.cast .Usize c.offset, c.index, core.convert.num.FromI64I32.from c.addend⟩

/-- The relocations that are left. -/
def left : bald_wasm_object.object.relocations.Records → List Reloc
  | .Compact v => v.val.map wide
  | .Wide v => v.val

theorem split_ok {α : Type} {s : Slice α} {o} (h : core.slice.Slice.split_first s = ok o) :
    (o = none ∧ s.val = []) ∨ ∃ x rest, o = some (x, rest) ∧ s.val = x :: rest.val := by
  unfold core.slice.Slice.split_first at h
  split at h
  next e => exact .inl ⟨(same h).symm, e⟩
  next x xs e => exact .inr ⟨x, _, (same h).symm, by simpa using e⟩

theorem next_ok {it it' : bald_wasm_object.object.relocations.Records} {o : Option Reloc}
    (h : bald_wasm_object.object.relocations.Iter.Insts.CoreIterTraitsIteratorIteratorReloc.next it = ok (o, it')) :
    (o = none ∧ left it = []) ∨ ∃ r, o = some r ∧ left it = r :: left it' := by
  unfold bald_wasm_object.object.relocations.Iter.Insts.CoreIterTraitsIteratorIteratorReloc.next at h
  cases it with
  | Compact v =>
    unbind h with o', ho
    rcases split_ok ho with ⟨rfl, e⟩ | ⟨x, rest, rfl, e⟩
    · simp [core.option.Try.branch, core.option.FromResidual.from_residual] at h
      exact .inl ⟨h.1.symm, by simp [left, e]⟩
    · simp [core.option.Try.branch, bald_wasm_object.object.relocations.Compact.decode, lift] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨_, rfl, by simp [left, e, wide]⟩
  | Wide v =>
    unbind h with o', ho
    rcases split_ok ho with ⟨rfl, e⟩ | ⟨x, rest, rfl, e⟩
    · simp [core.option.Try.branch, core.option.FromResidual.from_residual] at h
      exact .inl ⟨h.1.symm, by simp [left, e]⟩
    · simp [core.option.Try.branch, bald_wasm_object.object.Reloc.Insts.CoreCloneClone.clone, lift] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨_, rfl, by simp [left, e]⟩

/-- The symbol that a relocation names. Only one type names none. -/
def names (r : Reloc) : Std.Usize := UScalar.cast .Usize r.index

theorem symbol_ok {r : Reloc} {o} (h : bald_wasm_object.object.Reloc.symbol_index r = ok o) (kind : r.kind.val ≠ 6) : o = some r.index := by
  unfold bald_wasm_object.object.Reloc.symbol_index bald_wasm_object.object.Reloc.target at h
  have : ¬ r.kind = 6#u8 := fun e => kind (by rw [e]; rfl)
  simp only [this, ite_false] at h
  unbind h with i, h1
  cases same h1
  exact (same h).symm

theorem index_slice {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  by_cases lt : i.val < s.val.length
  · obtain ⟨y, run, is⟩ := Straight.result (Slice.index_usize_spec s i lt)
    cases same (run.symm.trans h)
    rw [List.getElem?_eq_getElem lt, is]
  · simp [Slice.index_usize, List.getElem?_eq_none (Nat.le_of_not_lt lt)] at h

/-- One arm of a match on the type. -/
theorem other {k : Std.U8} {n : Std.U8} (h : k = n → False) : k.val ≠ n.val := fun e => h (UScalar.eq_of_val_eq e)

/-- What `unknown_addresses` makes of a relocation in object `o` that is none of its results. -/
def Known {T : Type} (inst : core.ops.function.Fn T Row Bool) (imported : T) (pic : Bool) (o : Std.Usize) (r : Reloc) : Prop :=
  (r.kind.val ∈ [1, 3, 4, 14, 15, 18] → pic = false ∧ inst.call imported (o, names r) = ok false) ∧
  (r.kind.val ∈ [12, 24] → pic = false → inst.call imported (o, names r) = ok false)

theorem unknown_step {T : Type} {inst : core.ops.function.Fn T Row Bool} {pic : Bool} {imported : T} {o : Std.Usize}
    {found : alloc.vec.Vec Refused} {it} {next_} (run : unknown_in_loop.body inst pic imported o found it = ok next_) :
    (next_ = done found ∧ left it = []) ∨ ∃ r it' found', next_ = cont (found', it') ∧ left it = r :: left it' ∧
      (found' = found ∧ Known inst imported pic o r ∨ found'.val ≠ []) := by
  unfold unknown_in_loop.body at run
  unbind run with ⟨x, it'⟩, h1
  rcases next_ok h1 with ⟨rfl, e⟩ | ⟨r, rfl, e⟩
  · cases same run; exact .inl ⟨rfl, e⟩
  unbind run with whole, h2
  refine .inr ⟨r, it', ?_⟩
  have whole_ : whole = true ↔ r.kind.val ∈ [1, 3, 4, 14, 15, 18] := by
    split at h2 <;> cases same h2
    any_goals (rename_i k; rw [k]; decide)
    rename_i a b c d e f
    have a : r.kind.val ≠ 1 := other a
    have b : r.kind.val ≠ 3 := other b
    have c : r.kind.val ≠ 4 := other c
    have d : r.kind.val ≠ 14 := other d
    have e : r.kind.val ≠ 15 := other e
    have f : r.kind.val ≠ 18 := other f
    simp [a, b, c, d, e, f]
  have grown : ∀ {v x}, found.push x = ok v → v.val ≠ [] := fun h => by rw [pushed h]; simp
  have ask : ∀ {found'}, (do
          let b ← inst.call imported (o, names r)
          if b = true then do
            let v ← found.push {object := o, kind := r.kind, symbol := names r}
            ok (cont (v, it'))
          else ok (cont (found, it')) : Result (ControlFlow (alloc.vec.Vec Refused × bald_wasm_object.object.relocations.Records) (alloc.vec.Vec Refused))) =
        ok found' → ∃ v, found' = cont (v, it') ∧ (v = found ∧ inst.call imported (o, names r) = ok false ∨ v.val ≠ []) := by
    intro found' h
    unbind h with b, h3
    split at h
    · unbind h with v, h4
      exact ⟨v, (same h).symm, .inr (grown h4)⟩
    next no => exact ⟨found, (same h).symm, .inl ⟨rfl, by rw [h3]; simpa using no⟩⟩
  split at run
  · next yes =>
    have kind := whole_.mp yes
    unbind run with s, h3
    cases symbol_ok h3 (by intro six; rw [six] at kind; revert kind; decide)
    dsimp only at run
    unbind run with i, h4
    cases (lifted h4 : i = names r)
    split at run
    · unbind run with v, h5
      cases same run
      exact ⟨_, rfl, e, .inr (grown h5)⟩
    next low =>
    obtain ⟨v, rfl, ⟨rfl, call⟩ | more⟩ := ask run
    · exact ⟨_, rfl, e, .inl ⟨rfl, fun _ => ⟨by simpa using low, call⟩, fun _ _ => call⟩⟩
    · exact ⟨_, rfl, e, .inr more⟩
  next no =>
  have not : ¬ r.kind.val ∈ [1, 3, 4, 14, 15, 18] := fun x => no (whole_.mpr x)
  split at run
  · next high => cases same run; exact ⟨_, rfl, e, .inl ⟨rfl, fun x => absurd x not, fun _ low => by rw [high] at low; cases low⟩⟩
  unbind run with table, h3
  have table_ : table = true ↔ r.kind.val ∈ [12, 24] := by
    split at h3 <;> cases same h3
    any_goals (rename_i k; rw [k]; decide)
    rename_i a b
    have a : r.kind.val ≠ 12 := other a
    have b : r.kind.val ≠ 24 := other b
    simp [a, b]
  split at run
  · next yes =>
    have kind := table_.mp yes
    unbind run with s, h4
    cases symbol_ok h4 (by intro six; rw [six] at kind; revert kind; decide)
    dsimp only at run
    unbind run with i, h5
    cases (lifted h5 : i = names r)
    obtain ⟨v, rfl, ⟨rfl, call⟩ | more⟩ := ask run
    · exact ⟨_, rfl, e, .inl ⟨rfl, fun x => absurd x not, fun _ _ => call⟩⟩
    · exact ⟨_, rfl, e, .inr more⟩
  next no' =>
  cases same run
  exact ⟨_, rfl, e, .inl ⟨rfl, fun x => absurd x not, fun x => absurd (table_.mpr x) no'⟩⟩

theorem unknown_loop {T : Type} {inst : core.ops.function.Fn T Row Bool} {pic : Bool} {imported : T} {o : Std.Usize} : ∀ (rs : List Reloc) {it}
    {found out : alloc.vec.Vec Refused}, left it = rs → unknown_in_loop inst pic imported found o it = ok out → out.val = [] →
    found.val = [] ∧ ∀ r ∈ rs, Known inst imported pic o r := by
  intro rs
  induction rs with
  | nil =>
    intro it found out is run none_
    unfold unknown_in_loop at run
    rw [unroll] at run
    unbind run with next_, h
    rcases unknown_step h with ⟨rfl, _⟩ | ⟨r, it', found', _, e, _⟩
    · cases same run; exact ⟨none_, nofun⟩
    · rw [is] at e; cases e
  | cons r rs ih =>
    intro it found out is run none_
    unfold unknown_in_loop at run
    rw [unroll] at run
    unbind run with next_, h
    rcases unknown_step h with ⟨_, e⟩ | ⟨r', it', found', rfl, e, step_⟩
    · rw [is] at e; cases e
    rw [is] at e
    cases e
    obtain ⟨empty, all⟩ := ih rfl run none_
    rcases step_ with ⟨rfl, one⟩ | more
    · exact ⟨empty, List.forall_mem_cons.mpr ⟨one, all⟩⟩
    · exact absurd empty more

/-- The relocations of a live chunk, which comes with the number of its object. -/
def Has (objects : Slice bald_wasm_object.object.Object) (p : Std.Usize × bald_wasm_object.object.Chunk) (rs : List Reloc) : Prop :=
  ∃ o it, objects.val[p.1.val]? = some o ∧ bald_wasm_object.object.Object.relocs o p.2 = ok it ∧ left it = rs

/-- All results of a loop over the live chunks. -/
theorem slice_yields {α : Type} (s : Slice α) : (core.iter.traits.iterator.IteratorSliceIter α).Yields ⟨s, 0⟩ s.val := by
  have := core.iter.traits.iterator.Iterator.Yields.ofSlice s 0
  rwa [List.drop_zero] at this

theorem unknown_chunks {T : Type} {inst : core.ops.function.Fn T Row Bool} {pic : Bool} {imported : T} {objects : Slice bald_wasm_object.object.Object} :
    ∀ (ps : List (Std.Usize × bald_wasm_object.object.Chunk)) {iter} {found out : alloc.vec.Vec Refused},
    (core.iter.traits.iterator.IteratorSliceIter _).Yields iter ps → unknown_addresses_loop inst iter objects pic imported found = ok out →
    out.val = [] → found.val = [] ∧ ∀ p ∈ ps, ∃ rs, Has objects p rs ∧ ∀ r ∈ rs, Known inst imported pic p.1 r := by
  intro ps
  induction ps with
  | nil =>
    intro iter found out yields run none_
    cases yields with | nil stop =>
    unfold unknown_addresses_loop at run
    rw [unroll] at run
    unbind run with x, h
    unfold unknown_addresses_loop.body at h
    dsimp only at h
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from stop, bind_ok] at h
    cases same h
    cases same run
    exact ⟨none_, nofun⟩
  | cons p ps ih =>
    intro iter found out yields run none_
    cases yields with | cons next_ yields =>
    unfold unknown_addresses_loop at run
    rw [unroll] at run
    unbind run with x, h
    unfold unknown_addresses_loop.body at h
    dsimp only at h
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from next_, bind_ok] at h
    obtain ⟨o, c⟩ := p
    unbind h with found', h1
    cases same h
    obtain ⟨empty, all⟩ := ih yields run none_
    unfold unknown_in at h1
    unbind h1 with obj, h2
    unbind h1 with it, h3
    unbind h1 with it', h4
    cases same h4
    obtain ⟨start, one⟩ := unknown_loop _ rfl h1 empty
    exact ⟨start, List.forall_mem_cons.mpr ⟨⟨_, ⟨obj, it, index_slice h2, h3, rfl⟩, one⟩, all⟩⟩

/-- **Addresses that the linker doesn't know.** If `unknown_addresses` finds none, then in PIC output no live relocation asks for a whole address or
table index in a LEB field. In other output, none does for a symbol that a loader supplies, nor for an offset to its table entry. -/
theorem unknown_ok {T : Type} {inst : core.ops.function.Fn T Row Bool} {pic : Bool} {imported : T} {objects : Slice bald_wasm_object.object.Object}
    {chunks : Slice (Std.Usize × bald_wasm_object.object.Chunk)} {out : alloc.vec.Vec Refused}
    (run : unknown_addresses inst objects chunks pic imported = ok out) (none_ : out.val = []) :
    ∀ p ∈ chunks.val, ∃ rs, Has objects p rs ∧ ∀ r ∈ rs, Known inst imported pic p.1 r := by
  unfold unknown_addresses at run
  unbind run with iter, h
  cases same h
  exact (unknown_chunks _ (slice_yields chunks) run none_).2

/-! ### Words in code -/

theorem word_loop : ∀ (rs : List Reloc) {it}, left it = rs → has_word_loop it = ok false → ∀ r ∈ rs, r.kind.val ∉ [2, 5, 16, 19] := by
  intro rs
  induction rs with
  | nil => intro it _ _; nofun
  | cons r rs ih =>
    intro it is run
    unfold has_word_loop at run
    rw [unroll] at run
    unbind run with next_, h
    unfold has_word_loop.body at h
    unbind h with ⟨x, it'⟩, h1
    rcases next_ok h1 with ⟨_, e⟩ | ⟨r', rfl, e⟩
    · rw [is] at e; cases e
    rw [is] at e
    cases e
    unbind h with b, h2
    cases b with
    | true => cases same h; cases same run
    | false =>
    cases same h
    split at h2
    all_goals (cases same h2)
    rename_i a b c d
    have a : r.kind.val ≠ 2 := other a
    have b : r.kind.val ≠ 5 := other b
    have c : r.kind.val ≠ 16 := other c
    have d : r.kind.val ≠ 19 := other d
    exact List.forall_mem_cons.mpr ⟨by simp [a, b, c, d], ih rfl run⟩

theorem word_chunks {objects : Slice bald_wasm_object.object.Object} : ∀ (ps : List (Std.Usize × bald_wasm_object.object.Chunk)) {iter},
    (core.iter.traits.iterator.IteratorSliceIter _).Yields iter ps → words_in_code_loop iter objects = ok false →
    ∀ p ∈ ps, ∃ rs, Has objects p rs ∧ ∀ r ∈ rs, r.kind.val ∉ [2, 5, 16, 19] := by
  intro ps
  induction ps with
  | nil => intro iter _ _; nofun
  | cons p ps ih =>
    intro iter yields run
    cases yields with | cons next_ yields =>
    unfold words_in_code_loop at run
    rw [unroll] at run
    unbind run with x, h
    unfold words_in_code_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from next_, bind_ok] at h
    obtain ⟨o, c⟩ := p
    unbind h with b, h1
    cases b with
    | true => cases same h; cases same run
    | false =>
      cases same h
      unfold has_word at h1
      unbind h1 with obj, h2
      unbind h1 with it, h3
      unbind h1 with it', h4
      cases same h4
      exact List.forall_mem_cons.mpr ⟨⟨_, ⟨obj, it, index_slice h2, h3, rfl⟩, word_loop _ rfl h1⟩, ih yields run⟩

/-- **Words in code.** If `words_in_code` finds none, no function has an address in a field of fixed width. -/
theorem words_ok {objects : Slice bald_wasm_object.object.Object} {code : Slice (Std.Usize × bald_wasm_object.object.Chunk)}
    (run : words_in_code objects code = ok false) : ∀ p ∈ code.val, ∃ rs, Has objects p rs ∧ ∀ r ∈ rs, r.kind.val ∉ [2, 5, 16, 19] := by
  unfold words_in_code at run
  unbind run with iter, h
  cases same h
  exact word_chunks _ (slice_yields code) run

/-! ### Addresses from the loader -/

section
variable {T U : Type} {lead : core.ops.function.Fn T Row Row} {reach_ : core.ops.function.Fn U Row Reach} {resolve : T} {where_ : U}

/-- What `from_loader` makes of a relocation in object `o`, given the symbols `found` whose addresses come from the loader. -/
def Placed (lead : core.ops.function.Fn T Row Row) (reach_ : core.ops.function.Fn U Row Reach) (resolve : T) (where_ : U)
    (found : List Row) (o : Std.Usize) (r : Reloc) : Prop :=
  r.kind.val ∈ [2, 5, 7, 13, 16, 19, 23, 27] → ∃ t x, lead.call resolve (o, names r) = ok t ∧ reach_.call where_ t = ok x ∧
    (r.kind.val ∈ [23, 27] → x = .Here) ∧ (x = .Preempted → t ∈ found)

theorem Placed.more {a b : List Row} {o r} (h : Placed lead reach_ resolve where_ a o r) (sub : ∀ t ∈ a, t ∈ b) : Placed lead reach_ resolve where_ b o r :=
  fun k => by obtain ⟨t, x, one, two, near, there⟩ := h k; exact ⟨t, x, one, two, near, fun e => sub t (there e)⟩

theorem insert_ok {s s' : List Row} {x : Row} {b : Bool}
    (h : hashbrown_1.set.HashSet.insert (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize) (Pair.Insts.CoreHashHash
        Usize.Insts.CoreHashHash Usize.Insts.CoreHashHash) foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
        allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator s x = ok (b, s')) :
    (b = false → x ∈ s ∧ s' = s) ∧ (b = true → s' = x :: s) := by
  unfold hashbrown_1.set.HashSet.insert at h
  unbind h with there, h1
  cases same h
  have : ∀ (l : List Row) {there}, l.foldr (fun k rest => do
      let same ← (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize).partialEqInst.eq x k
      if same = true then ok true else rest) (ok false) = ok there → there = true → x ∈ l := by
    intro l
    induction l with
    | nil => intro there h t; rw [← same h] at t; cases t
    | cons k l ih =>
      intro there h t
      rw [List.foldr_cons] at h
      unbind h with eq, h2
      split at h
      · next yes =>
        subst yes
        obtain ⟨a, b⟩ := x
        obtain ⟨c, d⟩ := k
        have : a = c ∧ b = d := by
          simp [Pair.Insts.CoreCmpEq, Pair.Insts.CoreCmpPartialEqPair, core.tuple.PartialEqPair.eq, core.cmp.EqUsize, core.cmp.PartialEqUsize] at h2
          split at h2
          · next one => exact ⟨one, by simpa using h2⟩
          · cases same h2
        rw [this.1, this.2]
        exact .head _
      · exact .tail _ (ih h t)
  refine ⟨fun no => ?_, fun yes => ?_⟩
  · have : there = true := by simpa using no
    subst this
    exact ⟨this _ h1 rfl, rfl⟩
  · have : there = false := by simpa using yes
    subst this
    rfl

/-- Every symbol that was seen is a result. -/
def Kept (l : Loaded) : Prop := ∀ t ∈ (l.seen : List Row), t ∈ l.found.val

theorem equal_ok {x y : Reach} {b : Bool} (h : Reach.Insts.CoreCmpPartialEqReach.eq x y = ok b) : b = true ↔ x = y := by
  cases x <;> cases y <;> simp [Reach.Insts.CoreCmpPartialEqReach.eq, lift, Discriminant.read_discriminant, Reach.read_discriminant] at h <;> subst h <;> simp

abbrev Next := ControlFlow (Loaded × bald_wasm_object.object.relocations.Records) (Option Row × Loaded)

theorem take_ok {l : Loaded} (inv : Kept l) {x : Reach} {t : Row} {it : bald_wasm_object.object.relocations.Records} {next_ : Next}
    (h : (do
      let b ← Reach.Insts.CoreCmpPartialEqReach.eq x Reach.Preempted
      if b = true then do
        let (b2, hs) ← hashbrown_1.set.HashSet.insert (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize) (Pair.Insts.CoreHashHash
          Usize.Insts.CoreHashHash Usize.Insts.CoreHashHash) foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
          allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator l.seen t
        if b2 = true then do
          let v ← alloc.vec.Vec.push l.found t
          ok (cont ({ found := v, seen := hs }, it))
        else ok (cont ({ l with seen := hs }, it))
      else ok (cont (l, it)) : Result Next) = ok next_) :
    ∃ l', next_ = cont (l', it) ∧ Kept l' ∧ (∀ u ∈ l.found.val, u ∈ l'.found.val) ∧ (x = .Preempted → t ∈ l'.found.val) := by
  unbind h with b, h1
  have is := equal_ok h1
  split at h
  rotate_left
  · next no => cases same h; exact ⟨l, rfl, inv, fun _ m => m, fun e => absurd (is.mpr e) no⟩
  unbind h with ⟨b2, hs⟩, h2
  obtain ⟨old, new_⟩ := insert_ok h2
  simp only [uncurry_apply_pair] at h
  split at h
  · next yes =>
    unbind h with v, h3
    cases same h
    have grown := pushed h3
    refine ⟨_, rfl, fun u m => ?_, fun u m => by dsimp only; rw [grown]; simp [m], fun _ => by dsimp only; rw [grown]; simp⟩
    dsimp only at m ⊢
    rw [new_ yes] at m
    rw [grown]
    rcases List.mem_cons.mp m with rfl | m
    · simp
    · simp [inv u m]
  · next no =>
    cases same h
    obtain ⟨there, rfl⟩ := old (by simpa using no)
    exact ⟨_, rfl, inv, fun _ m => m, fun _ => inv t there⟩

theorem loaded_step {o : Std.Usize} {l : Loaded} (inv : Kept l) {it} {next_ : Next}
    (run : from_loader_in_loop.body lead reach_ resolve where_ o l it = ok next_) :
    (next_ = done (none, l) ∧ left it = []) ∨ (∃ t l', next_ = done (some t, l')) ∨ ∃ r it' l', next_ = cont (l', it') ∧ left it = r :: left it' ∧
      Kept l' ∧ (∀ u ∈ l.found.val, u ∈ l'.found.val) ∧ Placed lead reach_ resolve where_ l'.found.val o r := by
  unfold from_loader_in_loop.body at run
  unbind run with ⟨x, it'⟩, h1
  rcases next_ok h1 with ⟨rfl, e⟩ | ⟨r, rfl, e⟩
  · cases same run; exact .inl ⟨rfl, e⟩
  unbind run with near, h2
  have near_ : near = true ↔ r.kind.val ∈ [23, 27] := by
    split at h2 <;> cases same h2
    any_goals (rename_i k; rw [k]; decide)
    rename_i a b
    have a : r.kind.val ≠ 23 := other a
    have b : r.kind.val ≠ 27 := other b
    simp [a, b]
  split at run
  · next yes =>
    have kind := near_.mp yes
    unbind run with s, h3
    cases symbol_ok h3 (by intro six; rw [six] at kind; revert kind; decide)
    dsimp only at run
    unbind run with i, h4
    cases (lifted h4 : i = names r)
    unbind run with t, h5
    unbind run with x, h6
    unbind run with b, h7
    split at run
    · cases same run; exact .inr (.inl ⟨_, _, rfl⟩)
    next here_ =>
    have here_ : x = .Here := by
      unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h7
      unbind h7 with b', h8
      exact (equal_ok h8).mp (by have := same h7; rw [← this] at here_; simpa using here_)
    obtain ⟨l', rfl, kept, more, there⟩ := take_ok inv run
    exact .inr (.inr ⟨r, it', l', rfl, e, kept, more, fun _ => ⟨t, x, h5, h6, fun _ => here_, there⟩⟩)
  next no =>
  have not : ¬ r.kind.val ∈ [23, 27] := fun x => no (near_.mpr x)
  unbind run with b, h3
  have word : b = true ↔ r.kind.val ∈ [2, 5, 7, 13, 16, 19] := by
    split at h3 <;> cases same h3
    any_goals (rename_i k; rw [k]; decide)
    rename_i a b c d e f
    have a : r.kind.val ≠ 2 := other a
    have b : r.kind.val ≠ 5 := other b
    have c : r.kind.val ≠ 7 := other c
    have d : r.kind.val ≠ 13 := other d
    have e : r.kind.val ≠ 16 := other e
    have f : r.kind.val ≠ 19 := other f
    simp [a, b, c, d, e, f]
  split at run
  · next yes =>
    have kind := word.mp yes
    unbind run with s, h4
    cases symbol_ok h4 (by intro six; rw [six] at kind; revert kind; decide)
    dsimp only at run
    unbind run with i, h5
    cases (lifted h5 : i = names r)
    unbind run with t, h6
    unbind run with x, h7
    obtain ⟨l', rfl, kept, more, there⟩ := take_ok inv run
    exact .inr (.inr ⟨r, it', l', rfl, e, kept, more, fun _ => ⟨t, x, h6, h7, fun k => absurd k not, there⟩⟩)
  next no' =>
  cases same run
  refine .inr (.inr ⟨r, it', l, rfl, e, inv, fun _ m => m, fun k => ?_⟩)
  have a := fun x => no' (word.mpr x)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k a not
  rcases k with k | k | k | k | k | k | k | k <;> simp [k] at a not

theorem loaded_loop {o : Std.Usize} : ∀ (rs : List Reloc) {it} {l l' : Loaded}, Kept l → left it = rs →
    from_loader_in_loop lead reach_ resolve where_ l o it = ok (none, l') →
    Kept l' ∧ (∀ u ∈ l.found.val, u ∈ l'.found.val) ∧ ∀ r ∈ rs, Placed lead reach_ resolve where_ l'.found.val o r := by
  intro rs
  induction rs with
  | nil =>
    intro it l l' inv is run
    unfold from_loader_in_loop at run
    rw [unroll] at run
    unbind run with next_, h
    rcases loaded_step inv h with ⟨rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨r, it', found', _, e, _⟩
    · cases same run; exact ⟨inv, fun _ m => m, nofun⟩
    · cases same run
    · rw [is] at e; cases e
  | cons r rs ih =>
    intro it l l' inv is run
    unfold from_loader_in_loop at run
    rw [unroll] at run
    unbind run with next_, h
    rcases loaded_step inv h with ⟨_, e⟩ | ⟨_, _, rfl⟩ | ⟨r', it', l1, rfl, e, kept, more, one⟩
    · rw [is] at e; cases e
    · cases same run
    rw [is] at e
    cases e
    obtain ⟨kept', more', all⟩ := ih kept rfl run
    exact ⟨kept', fun u m => more' u (more u m), List.forall_mem_cons.mpr ⟨one.more more', all⟩⟩

theorem loaded_chunks {objects : Slice bald_wasm_object.object.Object} : ∀ (ps : List (Std.Usize × bald_wasm_object.object.Chunk)) {iter}
    {l : Loaded} {out : alloc.vec.Vec Row}, Kept l → (core.iter.traits.iterator.IteratorSliceIter _).Yields iter ps →
    from_loader_loop lead reach_ iter objects resolve where_ l = ok (.Ok out) →
    (∀ u ∈ l.found.val, u ∈ out.val) ∧ ∀ p ∈ ps, ∃ rs, Has objects p rs ∧ ∀ r ∈ rs, Placed lead reach_ resolve where_ out.val p.1 r := by
  intro ps
  induction ps with
  | nil =>
    intro iter l out inv yields run
    cases yields with | nil stop =>
    unfold from_loader_loop at run
    rw [unroll] at run
    unbind run with x, h
    unfold from_loader_loop.body at h
    dsimp only at h
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from stop, bind_ok] at h
    cases same h
    cases same run
    exact ⟨fun _ m => m, nofun⟩
  | cons p ps ih =>
    intro iter l out inv yields run
    cases yields with | cons next_ yields =>
    unfold from_loader_loop at run
    rw [unroll] at run
    unbind run with x, h
    unfold from_loader_loop.body at h
    dsimp only at h
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from next_, bind_ok] at h
    obtain ⟨o, c⟩ := p
    unbind h with ⟨wrong, l1⟩, h1
    cases wrong with
    | some t => cases same h; cases same run
    | none =>
      cases same h
      unfold from_loader_in at h1
      unbind h1 with obj, h2
      unbind h1 with it, h3
      unbind h1 with it', h4
      cases same h4
      obtain ⟨kept, more, one⟩ := loaded_loop _ inv rfl h1
      obtain ⟨more', all⟩ := ih kept yields run
      exact ⟨fun u m => more' u (more u m),
        List.forall_mem_cons.mpr ⟨⟨_, ⟨obj, it, index_slice h2, h3, rfl⟩, fun r m => (one r m).more more'⟩, all⟩⟩

/-- **Addresses from the loader.** If `from_loader` returns symbols, then each live pointer that counts from its own place leads to something at a
fixed distance in this module, and each symbol that a loader may supply is a result if its address is in a global or in a field of fixed width. -/
theorem loaded_ok {objects : Slice bald_wasm_object.object.Object} {chunks : Slice (Std.Usize × bald_wasm_object.object.Chunk)} {out : alloc.vec.Vec Row}
    (run : from_loader lead reach_ objects chunks resolve where_ = ok (.Ok out)) :
    ∀ p ∈ chunks.val, ∃ rs, Has objects p rs ∧ ∀ r ∈ rs, Placed lead reach_ resolve where_ out.val p.1 r := by
  unfold from_loader at run
  unbind run with hs, h1
  cases same h1
  unbind run with iter, h2
  cases same h2
  exact (loaded_chunks _ (fun t m => absurd m List.not_mem_nil) (slice_yields chunks) run).2

end

#print axioms unknown_ok
#print axioms words_ok
#print axioms loaded_ok

end WasmAsksFound
