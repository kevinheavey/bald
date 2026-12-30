import MachoLiveRooted

/-! An object that keeps three atoms for three reasons, for which the assumptions of `roots_exact` hold. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_live_roots
open MachoLiveRootCases (vec part symbol tells types calls)
open MachoLiveRooted (Called Inputs Answers Rooted Has)
namespace MachoLiveRootExample
-- Only one of the two modes has an assertion.
set_option linter.unusedSimpArgs false

/-- Section 0 has a weak definition that others may see, and a local one at the same place. Section 1 has initializers without a name. -/
def object : bald_macho_input.MachoObject (σ := Unit) :=
  { MachoLiveRootCases.object 0x2000#u32 with
    sections := vec [part 0, part 9]
    symbols := vec [symbol 15 0x80 0, symbol 14 0 0]
    sym_sect := vec [0#u32, 0#u32] }

/-- Name 0 means a weak definition in object 5. -/
def names : Names Unit Unit where
  definitions := ⟨vec [some (⟨5#u32, 7#u32⟩, true), none]⟩
  object_names := ⟨vec [0#usize, 2#usize], vec [0#u32, 1#u32]⟩
  auto_hidden := false
  asked := ()
  label := ()

theorem cont_step {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} {r : Result β} (step : body x = ok (cont y)) (rest : loop body y = r) : loop body x = r := by
  rw [loop.eq_def, step]; simpa using rest

theorem done_step {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (step : body x = ok (done y)) : loop body x = ok y := by
  rw [loop.eq_def, step]; simp

theorem picks {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  show Slice.index_usize v.slice i = ok x
  unfold Slice.index_usize
  rw [show v.slice[i]? = some x from (Slice.getElem?_Usize_eq _ _).trans h]

theorem pushes {α : Type} (v : alloc.vec.Vec α) (x : α) (few : v.val.length < 9) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w, run, is⟩ := Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))
  exact ⟨w, run, is⟩

abbrev Naming := bald_macho_ids.Naming

/-- A note in the list of owners. -/
theorem notes {w : Slice Naming} {s : Std.Usize} {v : Naming} (b : Bool) (n : Naming) (h : w.val[s.val]? = some v) (is : bald_macho_ids.Naming.note v b = ok n) :
    ∃ back, Slice.index_mut_usize w s = ok (v, back) ∧ bald_macho_ids.Naming.note v b = ok n ∧ (back n).val = w.val.set s.val n := by
  refine ⟨Slice.set w s, ?_, is, by simp⟩
  unfold Slice.index_mut_usize Slice.index_usize
  rw [show w[s]? = some v from (Slice.getElem?_Usize_eq _ _).trans h]
  simp

/-- Making a number of 32 bits. -/
theorem cut {k : Std.Usize} (small : k.val < 9) : bald_macho_ids.ObjectId.from_usize_unchecked k = ok (UScalar.cast .U32 k) ∧
    bald_macho_ids.InputSectionId.from_usize_unchecked k = ok (UScalar.cast .U32 k) ∧ bald_macho_ids.SymbolId.from_usize_unchecked k = ok (UScalar.cast .U32 k) := by
  have fits : k ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize) := by
    rw [UScalar.le_equiv]
    have : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = core.num.U32.MAX.val := by simp
    rw [this]
    have : core.num.U32.MAX.val = 4294967295 := by decide
    omega
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [bald_macho_ids.ObjectId.from_usize_unchecked, bald_macho_ids.InputSectionId.from_usize_unchecked, bald_macho_ids.SymbolId.from_usize_unchecked, lift, bind_ok,
      Straight.holds _ fits]

theorem same {k : Std.Usize} (small : k.val < 9) : (UScalar.cast .U32 k : Std.U32).val = k.val ∧ (UScalar.cast .Usize (UScalar.cast .U32 k : Std.U32) : Std.Usize).val = k.val := by
  have : (UScalar.cast .U32 k : Std.U32).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  exact ⟨this, by rw [← this]; simp⟩

/-- An atom of object 0. -/
theorem atoms {s : Std.Usize} (small : s.val < 9) : ∃ a, bald_macho_ids.AtomId.from_indices_unchecked 0#usize s = ok a ∧ UScalar.val a.object = 0 ∧ UScalar.val a.section = s.val := by
  refine ⟨⟨UScalar.cast .U32 0#usize, UScalar.cast .U32 s⟩, ?_, (same (by simp)).1, (same small).1⟩
  simp only [bald_macho_ids.AtomId.from_indices_unchecked, (cut (k := 0#usize) (by simp)).1, (cut small).2.1, bind_ok, bald_macho_ids.AtomId.new]

/-- The names of the two rows. -/
theorem named {k : Std.Usize} (small : k.val < 2) : ∃ i n, bald_macho_ids.InputSymbolId.from_indices_unchecked 0#usize k = ok i ∧
    bald_macho_names.ObjectNames.get names.object_names i = ok n ∧ UScalar.val n = k.val := by
  have few : k.val < 9 := by omega
  refine ⟨⟨UScalar.cast .U32 0#usize, UScalar.cast .U32 k⟩, ?_⟩
  obtain ⟨n, hn, is⟩ : ∃ n, names.object_names.names.val[k.val]? = some n ∧ UScalar.val n = k.val := by
    have : k.val = 0 ∨ k.val = 1 := by omega
    rcases this with h | h <;> rw [h] <;> exact ⟨_, rfl, rfl⟩
  refine ⟨n, by simp only [bald_macho_ids.InputSymbolId.from_indices_unchecked, (cut (k := 0#usize) (by simp)).1, (cut few).2.2, bind_ok, bald_macho_ids.InputSymbolId.new], ?_, is⟩
  unfold bald_macho_names.ObjectNames.get
  simp only [bald_macho_ids.InputSymbolId.impl.object, bald_macho_ids.InputSymbolId.impl.symbol, bald_macho_ids.ObjectId.index, bald_macho_ids.SymbolId.index, bind_ok]
  have zero := (same (k := 0#usize) (by simp)).2
  have own := (same few).2
  generalize (UScalar.cast .Usize (UScalar.cast .U32 0#usize : Std.U32) : Std.Usize) = o at zero ⊢
  generalize (UScalar.cast .Usize (UScalar.cast .U32 k : Std.U32) : Std.Usize) = k' at own ⊢
  have zero : o.val = 0 := by simpa using zero
  obtain ⟨p, a1, a2, hp⟩ := Straight.plusSize o 1#usize (by simp [zero]; scalar_tac)
  have hp : p.val = 1 := by simpa [zero] using hp
  have s1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) names.object_names.starts p = ok 2#usize := picks (by rw [hp]; rfl)
  have s0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) names.object_names.starts o = ok 0#usize := picks (by rw [zero]; rfl)
  obtain ⟨q, b1, b2, hq⟩ := Straight.minusSize 2#usize 0#usize (by simp)
  obtain ⟨r, c1, c2, hr⟩ := Straight.plusSize 0#usize k' (by simp [own]; scalar_tac)
  have lt : k' < q := by rw [UScalar.lt_equiv, hq, own]; simpa using small
  simp only [a1, a2, lift, bind_ok, bind_tc_ok, s1, s0, b1, b2, Straight.holds _ lt, c1, c2]
  exact picks (by rw [hr, own]; simpa using hn)

/-- What the table says of the two names. -/
theorem table {n : bald_macho_names.NameId} (small : UScalar.val n < 2) : ∃ i, bald_macho_names.NameId.index n = ok i ∧
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option (bald_macho_ids.AtomId × Bool))) (alloc.vec.Vec.deref names.definitions.targets) i =
      ok (some (if UScalar.val n = 0 then some (⟨5#u32, 7#u32⟩, true) else none)) := by
  refine ⟨_, rfl, ?_⟩
  show ok ((alloc.vec.Vec.deref names.definitions.targets)[(UScalar.cast .Usize n : Std.Usize)]?) = _
  congr 1
  rw [Slice.getElem?_Usize_eq, show (UScalar.cast .Usize n : Std.Usize).val = UScalar.val n by simp,
    show (alloc.vec.Vec.deref names.definitions.targets).val = names.definitions.targets.val by simp [alloc.vec.Vec.deref]]
  have : UScalar.val n = 0 ∨ UScalar.val n = 1 := by omega
  rcases this with h | h <;> rw [h] <;> rfl

abbrev first := symbol 15 0x80 0
abbrev second := symbol 14 0 0

theorem bits : MachoLiveRooted.stab first = false ∧ MachoLiveRooted.inside first = true ∧ MachoLiveRooted.external first = true ∧ MachoLiveRooted.weak first = true ∧
    MachoLiveRooted.hidden first = false ∧ MachoLiveRooted.pin first = false ∧
    MachoLiveRooted.stab second = false ∧ MachoLiveRooted.inside second = true ∧ MachoLiveRooted.external second = false ∧ MachoLiveRooted.pin second = false := by decide

theorem row0 {f : Found} {w : Slice Naming} (few : f.atoms.val.length < 9 ∧ f.lost.val.length < 9) (hw : w.val = [.Unnamed, .Unnamed]) :
    ∃ f' w', bald_macho_live_roots.symbol (tells [0]) (tells []) object 0#usize 0#usize names f w = ok (f', w') ∧ f'.atoms.val.length = f.atoms.val.length+1 ∧
      f'.lost.val = f.lost.val ++ [0#usize] ∧ w'.val = [.Marked, .Unnamed] := by
  obtain ⟨b1, b2, b3, b4, b5, b6, _⟩ := bits
  have hy : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) object.symbols 0#usize = ok first := picks rfl
  have ht : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_ids.InputSectionId) object.sym_sect 0#usize = ok 0#u32 := picks rfl
  unfold bald_macho_live_roots.symbol
  simp only [hy, bind_ok, MachoLiveRooted.stab_is, MachoLiveRooted.inside_is, MachoLiveRooted.ext_is, MachoLiveRooted.weak_is, b1, b2, b3, b4, Bool.false_eq_true, ite_true, ite_false, ht,
    bald_macho_ids.InputSectionId.index]
  have zero : (UScalar.cast .Usize 0#u32 : Std.Usize).val = 0 := by simp
  generalize (UScalar.cast .Usize 0#u32 : Std.Usize) = s at zero ⊢
  have within : ¬s ≥ alloc.vec.Vec.len object.sections := by
    show ¬_ ≤ _
    rw [UScalar.le_equiv, zero, alloc.vec.Vec.len_val]
    decide
  obtain ⟨a, ha, a1, a2⟩ := atoms (s := s) (by rw [zero]; decide)
  -- The weak definition: another one replaces it, and stays.
  obtain ⟨v, hv, len⟩ : ∃ v, bald_macho_live_roots.weak (tells [0]) (tells []) first a 0#usize names f.atoms = ok (true, v) ∧ v.val.length = f.atoms.val.length+1 := by
    obtain ⟨i, n, hi, hn, is⟩ := named (k := 0#usize) (by simp)
    have is : UScalar.val n = 0 := by simpa using is
    obtain ⟨j, hj, got⟩ := table (n := n) (by omega)
    rw [ite_eq_left is] at got
    obtain ⟨v, hv, long⟩ := pushes f.atoms ⟨5#u32, 7#u32⟩ few.1
    have zero : UScalar.cast .Usize a.object = 0#usize := (UScalar.eq_equiv _ _).mpr (by simp [a1])
    have other : core.cmp.PartialEq.ne.trait_default bald_macho_ids.AtomId.Insts.CoreCmpPartialEqAtomId ⟨5#u32, 7#u32⟩ a = ok true := by
      have : (5#u32 : bald_macho_ids.ObjectId) ≠ a.object := fun h => by rw [← h] at a1; exact absurd a1 (by decide)
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, bald_macho_ids.AtomId.Insts.CoreCmpPartialEqAtomId.eq,
        bald_macho_ids.ObjectId.Insts.CoreCmpPartialEqObjectId.eq, this]
    refine ⟨v, ?_, by rw [long]; simp⟩
    unfold bald_macho_live_roots.weak bald_macho_live_roots.exported
    simp only [bald_macho_ids.AtomId.impl.object, bald_macho_ids.ObjectId.index, bind_ok, zero, hi, hn, MachoLiveRooted.ext_is, MachoLiveRooted.hidden_is, MachoLiveRooted.weak_is, b3, b4, b5,
      Bool.false_eq_true, ite_true, ite_false, bald_macho_live_definitions.Definitions.leads, bald_macho_live_definitions.Definitions.loses, hj, got, other]
    have shown : (names.auto_hidden = true) = False := by simp [names]
    have call : (tells [0]).call names.asked 0#usize = ok true := rfl
    have ref : (first.n_desc &&& bald_macho_types.N_WEAK_REF != 0#u16) = false := by unfold bald_macho_types.N_WEAK_REF; decide
    simp only [shown, ite_false, lift, bind_ok, bind_tc_ok, ref, Bool.false_eq_true, call, ite_true, hv]
    simp [hv, other]
  obtain ⟨back, h1, h2, h3⟩ := notes (w := w) (s := s) true .Marked (by rw [hw, zero]; rfl) (by rw [MachoLiveRooted.note_is])
  obtain ⟨l, hl, long⟩ := pushes f.lost 0#usize few.2
  refine ⟨{ atoms := v, names := f.names, private_common := f.private_common, lost := l }, back .Marked, ?_, len, long, by rw [h3, hw, zero]; rfl⟩
  simp only [within, ite_false, ha, hv, bind_ok, h1]
  simp [h2, hl]

theorem row1 {f : Found} {w : Slice Naming} (hw : w.val = [.Marked, .Unnamed]) :
    ∃ w', bald_macho_live_roots.symbol (tells [0]) (tells []) object 0#usize 1#usize names f w = ok (f, w') ∧ w'.val = [.Unmarked, .Unnamed] := by
  obtain ⟨_, _, _, _, _, _, b1, b2, b3, b4⟩ := bits
  have hy : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) object.symbols 1#usize = ok second := picks rfl
  have ht : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_ids.InputSectionId) object.sym_sect 1#usize = ok 0#u32 := picks rfl
  unfold bald_macho_live_roots.symbol bald_macho_live_roots.exported
  simp only [hy, bind_ok, MachoLiveRooted.stab_is, MachoLiveRooted.inside_is, MachoLiveRooted.ext_is, b1, b2, b3, Bool.false_eq_true, ite_true, ite_false, ht,
    bald_macho_ids.InputSectionId.index, MachoLiveRooted.pin_is, b4]
  have zero : (UScalar.cast .Usize 0#u32 : Std.Usize).val = 0 := by simp
  generalize (UScalar.cast .Usize 0#u32 : Std.Usize) = s at zero ⊢
  have within : ¬s ≥ alloc.vec.Vec.len object.sections := by
    show ¬_ ≤ _
    rw [UScalar.le_equiv, zero, alloc.vec.Vec.len_val]
    decide
  obtain ⟨a, ha, a1, a2⟩ := atoms (s := s) (by rw [zero]; decide)
  obtain ⟨back, h1, h2, h3⟩ := notes (w := w) (s := s) false .Unmarked (by rw [hw, zero]; rfl) (by rw [MachoLiveRooted.note_is])
  have call : (tells []).call names.label 1#usize = ok false := rfl
  refine ⟨back .Unmarked, ?_, by rw [h3, hw, zero]; rfl⟩
  simp only [within, ite_false, ha, bind_ok, call, Bool.false_eq_true, h1]
  simp [h2]

/-- The replaced copy stays for its second name. -/
theorem again {f : Found} {w : Slice Naming} (few : f.atoms.val.length < 9) (hw : w.val = [.Unmarked, .Unnamed]) :
    ∃ v, bald_macho_live_roots.lost (tells [0]) (tells []) object 0#usize 0#usize names f w = ok { f with atoms := v } ∧ v.val.length = f.atoms.val.length+1 := by
  obtain ⟨_, _, _, _, _, b6, _⟩ := bits
  have hy : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) object.symbols 0#usize = ok first := picks rfl
  have ht : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_ids.InputSectionId) object.sym_sect 0#usize = ok 0#u32 := picks rfl
  unfold bald_macho_live_roots.lost
  simp only [ht, bind_ok, bald_macho_ids.InputSectionId.index, hy, MachoLiveRooted.pin_is, b6]
  have zero : (UScalar.cast .Usize 0#u32 : Std.Usize).val = 0 := by simp
  generalize (UScalar.cast .Usize 0#u32 : Std.Usize) = s at zero ⊢
  have own : Slice.index_usize w s = ok .Unmarked := by
    unfold Slice.index_usize
    rw [show w[s]? = some .Unmarked from (Slice.getElem?_Usize_eq _ _).trans (by rw [hw, zero]; rfl)]
  obtain ⟨a, ha, _⟩ := atoms (s := s) (by rw [zero]; decide)
  obtain ⟨v, hv, long⟩ := pushes f.atoms a few
  have call : (tells [0]).call names.asked 0#usize = ok true := rfl
  simp only [own, bind_ok, MachoLiveRooted.marked_is, Bool.false_eq_true, ite_false, call, ite_true, ha, hv]
  exact ⟨v, rfl, by rw [long]; simp⟩

/-- A step that returns, and the rest. -/
theorem one {α β : Type} {m : Result α} {x : α} {f : α → Result β} {r : Result β} (h : m = ok x) (rest : f x = r) : (m >>= f) = r := by
  rw [h]; simpa using rest

theorem parts : is_root object (part 0) = ok false ∧ is_root object (part 9) = ok true := by
  unfold is_root bald_macho_input.MachoSection.sect_type
  constructor
  · have type : (part 0).flags &&& bald_macho_types.SECTION_TYPE = 0#u32 := by unfold bald_macho_types.SECTION_TYPE; decide
    have flag : (part 0).flags &&& bald_macho_types.S_ATTR_NO_DEAD_STRIP = 0#u32 := by unfold bald_macho_types.S_ATTR_NO_DEAD_STRIP; decide
    have cut : ¬object.flags &&& bald_macho_types.MH_SUBSECTIONS_VIA_SYMBOLS = 0#u32 := by unfold bald_macho_types.MH_SUBSECTIONS_VIA_SYMBOLS; decide
    have named : root_by_name (part 0) = ok false := rfl
    simp only [type, bind_ok]
    refine one (x := false) rfl ?_
    simp [lift, flag, cut, named]
  · have type : (part 9).flags &&& bald_macho_types.SECTION_TYPE = 9#u32 := by unfold bald_macho_types.SECTION_TYPE; decide
    simp only [type, bind_ok]
    refine one (x := true) rfl ?_
    simp

theorem next (lo hi : Std.Usize) : (lo.val < hi.val → ∃ j : Std.Usize, j.val = lo.val+1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo, hi⟩ = ok (some lo, ⟨j, hi⟩)) ∧
    (¬lo.val < hi.val → core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo, hi⟩ = ok (none, ⟨lo, hi⟩)) :=
  ⟨MachoLiveRooted.next_some, MachoLiveRooted.next_none⟩

theorem is_one {a b : Std.Usize} (h : a.val = b.val) : a = b := (UScalar.eq_equiv _ _).mpr h

/-- **The function returns**, and keeps three atoms: the chosen definition for others, the replaced one for its second name, and the initializers. -/
theorem runs : ∃ f, object_roots (tells [0]) (tells []) object 0#usize names = ok f ∧ f.atoms.val.length = 3 := by
  obtain ⟨w0, hw0, w0is, _⟩ := Straight.result (alloc.vec.from_elem_global_spec bald_macho_ids.Naming.Insts.CoreCloneClone .Unnamed (alloc.vec.Vec.len object.sections) rfl)
  have w0is : w0.val = [.Unnamed, .Unnamed] := by rw [w0is]; rfl
  let f0 : Found := ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, false, alloc.vec.Vec.new _⟩
  have fresh : Found.Insts.CoreDefaultDefault.default = ok f0 := by
    simp [Found.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.default.DefaultBool.default, f0]
  obtain ⟨f1, w1, r0, a1, l1, w1is⟩ := row0 (f := f0) (w := w0.slice) (by simp [f0]) w0is
  obtain ⟨w2, r1, w2is⟩ := row1 (f := f1) (w := w1) w1is
  have a1 : f1.atoms.val.length = 1 := by rw [a1]; rfl
  have l1 : f1.lost.val = [0#usize] := by rw [l1]; rfl
  obtain ⟨v, r2, a2⟩ := again (f := f1) (w := alloc.vec.Vec.deref (⟨w2⟩ : alloc.vec.Vec Naming)) (by omega) (by simp only [alloc.vec.Vec.deref, Slice.from_val]; exact w2is)
  have own0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Naming) ⟨w2⟩ 1#usize = ok .Unnamed := picks (by show w2.val[1]? = _; rw [w2is]; rfl)
  obtain ⟨a, ha, _⟩ := atoms (s := 1#usize) (by simp)
  obtain ⟨v', hv', long⟩ := pushes v a (by omega)
  obtain ⟨j1, h1, n1⟩ := (next 0#usize 2#usize).1 (by simp)
  obtain ⟨j2, h2, n2⟩ := (next 1#usize 2#usize).1 (by simp)
  obtain ⟨j3, h3, n3⟩ := (next 0#usize 1#usize).1 (by simp)
  obtain rfl : j1 = 1#usize := is_one (by simpa using h1)
  obtain rfl : j2 = 2#usize := is_one (by simpa using h2)
  obtain rfl : j3 = 1#usize := is_one (by simpa using h3)
  have e2 := (next 2#usize 2#usize).2 (by simp)
  have e1 := (next 1#usize 1#usize).2 (by simp)
  have s2 : alloc.vec.Vec.len object.symbols = 2#usize := is_one (by rw [alloc.vec.Vec.len_val]; rfl)
  have p2 : alloc.vec.Vec.len object.sections = 2#usize := is_one (by rw [alloc.vec.Vec.len_val]; rfl)
  have q1 : alloc.vec.Vec.len f1.lost = 1#usize := is_one (by rw [alloc.vec.Vec.len_val]; exact congrArg List.length l1)
  have x0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) f1.lost 0#usize = ok 0#usize := picks (by rw [l1]; rfl)
  have y0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (bald_macho_input.MachoSection (σ := Unit))) object.sections 0#usize = ok (part 0) := picks rfl
  have y1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (bald_macho_input.MachoSection (σ := Unit))) object.sections 1#usize = ok (part 9) := picks rfl
  refine ⟨{ atoms := v', names := f1.names, private_common := f1.private_common, lost := f1.lost }, ?_, by rw [long]; simp; omega⟩
  rw [p2] at hw0
  unfold object_roots
  simp only [fresh, bind_ok, s2, p2, hw0]
  refine one (x := (f1, (⟨w2⟩ : alloc.vec.Vec Naming))) ?_ ?_
  · unfold object_roots_loop0
    refine cont_step (y := ((⟨1#usize, 2#usize⟩ : core.ops.range.Range Std.Usize), f1, (⟨w1⟩ : alloc.vec.Vec Naming))) ?_ (cont_step (y := ((⟨2#usize, 2#usize⟩ : core.ops.range.Range Std.Usize), f1, (⟨w2⟩ : alloc.vec.Vec Naming))) ?_ (done_step ?_))
    · simp only [object_roots_loop0.body, n1, bind_ok]
      change (lift (alloc.vec.Vec.deref_mut w0) >>= _) = _
      refine one rfl ?_
      exact one r0 rfl
    · simp only [object_roots_loop0.body, n2, bind_ok]
      change (lift (alloc.vec.Vec.deref_mut (⟨w1⟩ : alloc.vec.Vec Naming)) >>= _) = _
      refine one rfl ?_
      exact one r1 rfl
    · simp only [object_roots_loop0.body, e2, bind_ok]; rfl
  refine one (x := { f1 with atoms := v }) ?_ ?_
  · rw [q1]
    unfold object_roots_loop1
    refine cont_step (y := ((⟨1#usize, 1#usize⟩ : core.ops.range.Range Std.Usize), { f1 with atoms := v })) ?_ (done_step ?_)
    · simp only [object_roots_loop1.body, n3, bind_ok]
      change (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) f1.lost 0#usize >>= _) = _
      exact one x0 (one r2 rfl)
    · simp only [object_roots_loop1.body, e1, bind_ok]; rfl
  · unfold object_roots_loop2
    refine cont_step (y := ((⟨1#usize, 2#usize⟩ : core.ops.range.Range Std.Usize), { f1 with atoms := v })) ?_ (cont_step (y := ((⟨2#usize, 2#usize⟩ : core.ops.range.Range Std.Usize), { f1 with atoms := v' })) ?_ (done_step ?_))
    · simp only [object_roots_loop2.body, n1, bind_ok]
      change (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (bald_macho_input.MachoSection (σ := Unit))) object.sections 0#usize >>= _) = _
      exact one y0 (one parts.1 rfl)
    · simp only [object_roots_loop2.body, n2, bind_ok]
      change (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (bald_macho_input.MachoSection (σ := Unit))) object.sections 1#usize >>= _) = _
      exact one y1 (one parts.2 (one own0 (one (MachoLiveRooted.marked_is _) (one ha (one hv' rfl)))))
    · simp only [object_roots_loop2.body, e2, bind_ok]; rfl

/-- The numbers of names, as the table gives them. -/
theorem numbers : ∃ called, Called names.object_names called ∧ called 0 0 = 0 ∧ called 0 1 = 1 := by
  classical
  let Gives (o k n : Nat) : Prop := ∃ (o' k' : Std.Usize) (i : bald_macho_ids.InputSymbolId) (m : bald_macho_names.NameId), o'.val = o ∧ k'.val = k ∧ bald_macho_ids.InputSymbolId.from_indices_unchecked o' k' = ok i ∧
    bald_macho_names.ObjectNames.get names.object_names i = ok m ∧ UScalar.val m = n
  have only_ : ∀ {o k n n'}, Gives o k n → Gives o k n' → n = n' := by
    rintro o k n n' ⟨a, b, i, m, ha, hb, hi, hm, e⟩ ⟨a', b', i', m', ha', hb', hi', hm', e'⟩
    obtain rfl := is_one (ha.trans ha'.symm)
    obtain rfl := is_one (hb.trans hb'.symm)
    have := hi.symm.trans hi'
    simp only [ok.injEq] at this
    subst this
    have := hm.symm.trans hm'
    simp only [ok.injEq] at this
    subst this
    exact e.symm.trans e'
  refine ⟨fun o k => if h : ∃ n, Gives o k n then h.choose else 0, fun o k i n hi hn => ?_, ?_⟩
  · have h : ∃ n, Gives o.val k.val n := ⟨_, o, k, i, n, rfl, rfl, hi, hn, rfl⟩
    show _ = dite _ _ _
    rw [dite_eq_left h]
    exact only_ ⟨o, k, i, n, rfl, rfl, hi, hn, rfl⟩ h.choose_spec
  · constructor
    · obtain ⟨i, n, hi, hn, is⟩ := named (k := 0#usize) (by simp)
      have h : Gives 0 0 0 := ⟨0#usize, 0#usize, i, n, by simp, by simp, hi, hn, by simpa using is⟩
      show dite _ _ _ = _
      rw [dite_eq_left ⟨0, h⟩]
      exact only_ (Classical.choose_spec (⟨0, h⟩ : ∃ n, Gives 0 0 n)) h
    · obtain ⟨i, n, hi, hn, is⟩ := named (k := 1#usize) (by simp)
      have h : Gives 0 1 1 := ⟨0#usize, 1#usize, i, n, by simp, by simp, hi, hn, by simpa using is⟩
      show dite _ _ _ = _
      rw [dite_eq_left ⟨1, h⟩]
      exact only_ (Classical.choose_spec (⟨1, h⟩ : ∃ n, Gives 0 1 n)) h

theorem answers (l : List Nat) : Answers (tells l) () (fun k => l.contains k) := fun k b h => by
  have h : ok (l.contains k.val) = ok b := h
  simpa using h.symm

/-- **All that `roots_exact` assumes holds for this object.** -/
theorem rooted : ∃ f called, object_roots (tells [0]) (tells []) object 0#usize names = ok f ∧ called 0 0 = 0 ∧ called 0 1 = 1 ∧
    Rooted object 0 names called (fun k => [0].contains k) (fun k => [].contains k) f := by
  obtain ⟨f, run, _⟩ := runs
  obtain ⟨called, known, zero, one⟩ := numbers
  exact ⟨f, called, run, zero, one, by simpa using MachoLiveRooted.roots_exact (at_ := 0#usize) ⟨known, answers _, answers _⟩ ⟨by simp, by decide⟩ run⟩

/-- So the chosen definition in object 5 is a root, and both atoms here are. -/
theorem keeps : ∃ f, object_roots (tells [0]) (tells []) object 0#usize names = ok f ∧ (⟨5#u32, 7#u32⟩ : bald_macho_ids.AtomId) ∈ f.atoms.val ∧ Has f 0 0 ∧ Has f 0 1 := by
  obtain ⟨f, called, run, zero, _, rooted⟩ := rooted
  obtain ⟨b1, b2, b3, b4, b5, b6, c1, c2, c3, c4⟩ := bits
  have here : MachoLiveRooted.Here object 0 first 0 := ⟨rfl, b1, b2, 0#u32, rfl, rfl, by decide⟩
  have other : MachoLiveRooted.Here object 1 second 0 := ⟨rfl, c1, c2, 0#u32, rfl, rfl, by decide⟩
  have entry : MachoLiveRooted.entry names 0 = some (some (⟨5#u32, 7#u32⟩, true)) := rfl
  refine ⟨f, run, ?_, ?_, ?_⟩
  · refine (rooted.rows 0).chosen first 0 here b3 b4 (.inl ?_) _ true (by rw [zero]; exact entry)
    simp [MachoLiveRooted.shown, MachoLiveRooted.auto, b3, b4, b5, names]
    decide
  · have := rooted.lost 0 first 0 ⟨here, b3, b4, _, by rw [zero]; exact entry, fun a b e is => by
      cases e
      exact absurd is.1 (by simp)⟩ (fun h => by
        have := h.2 1 second ⟨other, .inr rfl⟩
        exact absurd (c3.symm.trans this.2.1) (by simp)) (by simp)
    simpa using this
  · have := rooted.sections 1 (part 9) rfl (MachoLiveRooted.forced _ (.inl (by decide))) (fun h => by
      obtain ⟨k, y, ⟨h1, _, _, t, h2, h3, _⟩, _⟩ := h.1
      match k with
      | 0 => cases h2; exact absurd h3 (by decide)
      | 1 => cases h2; exact absurd h3 (by decide)
      | k+2 => cases h2)
    simpa using this

/-- The same object without the promise that its sections may be cut keeps all of section 0. -/
theorem uncut : MachoLiveRooted.Forced { object with flags := 0#u32 } (part 0) :=
  MachoLiveRooted.whole (by decide) (by decide) (by decide) fun b h => by
    have h : ok false = ok b := h
    simpa using h.symm

#print axioms rooted
#print axioms keeps
#print axioms uncut
end MachoLiveRootExample
