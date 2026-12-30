import MachoLiveNamed

/-! An object with a weak definition and a strong one in two atoms, for which the assumptions of `offer_exact`, `first_is` and `target_exact` hold. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_live_definitions
open MachoLiveNameCases (vec slice symbol atom written get types calls)
open MachoLiveNamed (Offers Called Heard Hears place)
open MachoNameChoice (Def)
namespace MachoLiveNamedExample
-- Only one of the two modes has an assertion.
set_option linter.unusedSimpArgs false

abbrev weak := symbol 15 128
abbrev strong := symbol 15 0
def object : bald_macho_input.MachoObject (σ := Unit) := { MachoLiveNameCases.object with symbols := vec [weak, strong], sym_sect := vec [0#u32, 1#u32] }
/-- Both rows have name 7, as if they were from two files. -/
def names : bald_macho_names.ObjectNames := ⟨vec [0#usize, 2#usize], vec [7#u32, 7#u32]⟩

theorem picks {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  show Slice.index_usize v.slice i = ok x
  unfold Slice.index_usize
  rw [show v.slice[i]? = some x from (Slice.getElem?_Usize_eq _ _).trans h]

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

theorem named {k : Std.Usize} (small : k.val < 2) : ∃ i, bald_macho_ids.InputSymbolId.from_indices_unchecked 0#usize k = ok i ∧ bald_macho_names.ObjectNames.get names i = ok 7#u32 := by
  have few : k.val < 9 := by omega
  refine ⟨⟨UScalar.cast .U32 0#usize, UScalar.cast .U32 k⟩,
    by simp only [bald_macho_ids.InputSymbolId.from_indices_unchecked, (cut (k := 0#usize) (by simp)).1, (cut few).2.2, bind_ok, bald_macho_ids.InputSymbolId.new], ?_⟩
  have hn : names.names.val[k.val]? = some 7#u32 := by
    have : k.val = 0 ∨ k.val = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  unfold bald_macho_names.ObjectNames.get
  simp only [bald_macho_ids.InputSymbolId.impl.object, bald_macho_ids.InputSymbolId.impl.symbol, bald_macho_ids.ObjectId.index, bald_macho_ids.SymbolId.index, bind_ok]
  have zero := (same (k := 0#usize) (by simp)).2
  have own := (same few).2
  generalize (UScalar.cast .Usize (UScalar.cast .U32 0#usize : Std.U32) : Std.Usize) = o at zero ⊢
  generalize (UScalar.cast .Usize (UScalar.cast .U32 k : Std.U32) : Std.Usize) = k' at own ⊢
  have zero : o.val = 0 := by simpa using zero
  obtain ⟨p, a1, a2, hp⟩ := Straight.plusSize o 1#usize (by simp [zero]; scalar_tac)
  have hp : p.val = 1 := by simpa [zero] using hp
  have s1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) names.starts p = ok 2#usize := picks (by rw [hp]; rfl)
  have s0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) names.starts o = ok 0#usize := picks (by rw [zero]; rfl)
  obtain ⟨q, b1, b2, hq⟩ := Straight.minusSize 2#usize 0#usize (by simp)
  obtain ⟨r, c1, c2, hr⟩ := Straight.plusSize 0#usize k' (by simp [own]; scalar_tac)
  have lt : k' < q := by rw [UScalar.lt_equiv, hq, own]; simpa using small
  simp only [a1, a2, lift, bind_ok, bind_tc_ok, s1, s0, b1, b2, Straight.holds _ lt, c1, c2]
  exact picks (by rw [hr, own]; simpa using hn)

/-- Each row is offered. -/
theorem row {k : Std.Usize} {y : bald_macho_types.Nlist64} {s : Std.U32} (hy : object.symbols.val[k.val]? = some y) (hs : object.sym_sect.val[k.val]? = some s) (type : y.n_type = 15#u8)
    (few : k.val < 2) (t) : ∃ t', offer_row written object 0#usize k names t = ok t' := by
  obtain ⟨i, hi, hn⟩ := named few
  have flags : (y.n_type &&& (bald_macho_types.N_STAB ||| bald_macho_types.N_TYPE ||| bald_macho_types.N_EXT) != bald_macho_types.N_SECT ||| bald_macho_types.N_EXT) = false := by
    rw [type]
    unfold bald_macho_types.N_STAB bald_macho_types.N_TYPE bald_macho_types.N_EXT bald_macho_types.N_SECT
    decide
  have small : s.val < 2 := by
    have : k.val = 0 ∨ k.val = 1 := by omega
    rcases this with h | h <;> rw [h] at hs <;> cases hs <;> decide
  have cast : (UScalar.cast .Usize s : Std.Usize).val = s.val := by simp
  have within : (UScalar.cast .Usize s : Std.Usize) < alloc.vec.Vec.len object.sections := by
    rw [UScalar.lt_equiv, cast, alloc.vec.Vec.len_val]; exact small
  have defined_ : defines object k y = ok (some s) := by
    unfold defines
    simp only [lift, bind_ok, bind_tc_ok, flags, Bool.false_eq_true, ite_false, picks hs, bald_macho_ids.InputSectionId.index, within, ite_true]
    have : bald_macho_input.MachoObject.is_lto_weak_loser object k = ok false := rfl
    rw [this]
    simp [core.bool.Bool.then_some]
  obtain ⟨l, hl, _⟩ := MachoLiveNamed.later
  have e1 := Straight.shl (UScalar.cast .U64 (0#usize : Std.Usize)) 32#i32 (by decide)
  have e2 := Straight.shlU64 (UScalar.cast .U64 (0#usize : Std.Usize)) 32#i32 (by decide)
  have tiny : (UScalar.cast .Usize s : Std.Usize).val < 9 := by omega
  unfold offer_row
  simp only [picks hy, bind_ok, defined_, hi, hn, lift, bind_tc_ok, hl, e1, e2, bald_macho_ids.InputSectionId.index, bald_macho_names.NameId.index,
    bald_macho_ids.AtomId.from_indices_unchecked, (cut (k := 0#usize) (by simp)).1, (cut tiny).2.1, bald_macho_ids.AtomId.new]
  cases y.n_desc &&& bald_macho_types.N_WEAK_DEF != 0#u16
  · simp only [Bool.false_eq_true, ite_false, bind_ok]; exact ⟨_, rfl⟩
  · simp only [ite_true, bind_ok]; exact ⟨_, rfl⟩

theorem cont_step {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} {r : Result β} (step : body x = ok (cont y)) (rest : loop body y = r) : loop body x = r := by
  rw [loop.eq_def, step]; simpa using rest

theorem done_step {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (step : body x = ok (done y)) : loop body x = ok y := by
  rw [loop.eq_def, step]; simp

/-- A step that returns, and the rest. -/
theorem one {α β : Type} {m : Result α} {x : α} {f : α → Result β} {r : Result β} (h : m = ok x) (rest : f x = r) : (m >>= f) = r := by
  rw [h]; simpa using rest

theorem runs : ∃ t, offer written object 0#usize names [] = ok t := by
  obtain ⟨t1, r1⟩ := row (k := 0#usize) (y := weak) (s := 0#u32) rfl rfl rfl (by simp) []
  obtain ⟨t2, r2⟩ := row (k := 1#usize) (y := strong) (s := 1#u32) rfl rfl rfl (by simp) t1
  refine ⟨t2, ?_⟩
  have two : alloc.vec.Vec.len object.symbols = 2#usize := (UScalar.eq_equiv _ _).mpr (by rw [alloc.vec.Vec.len_val]; rfl)
  obtain ⟨j1, h1, n1⟩ := MachoLiveNamed.next_some (lo := 0#usize) (hi := 2#usize) (by simp)
  obtain ⟨j2, h2, n2⟩ := MachoLiveNamed.next_some (lo := 1#usize) (hi := 2#usize) (by simp)
  obtain rfl : j1 = 1#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h1)
  obtain rfl : j2 = 2#usize := (UScalar.eq_equiv _ _).mpr (by simpa using h2)
  have e := MachoLiveNamed.next_none (lo := 2#usize) (hi := 2#usize) (by simp)
  unfold offer offer_loop
  rw [two]
  refine cont_step (y := ((⟨1#usize, 2#usize⟩ : core.ops.range.Range Std.Usize), t1)) ?_
    (cont_step (y := ((⟨2#usize, 2#usize⟩ : core.ops.range.Range Std.Usize), t2)) ?_ (done_step ?_))
  · simp only [offer_loop.body]
    exact one n1 (one r1 rfl)
  · simp only [offer_loop.body]
    exact one n2 (one r2 rfl)
  · simp only [offer_loop.body]
    exact one e rfl

theorem hears : Hears written fun t => t := ⟨fun _ _ _ _ _ h => by have h : ok _ = ok _ := h; simpa [eq_comm] using h⟩

theorem known : Called names fun _ _ => 7 := by
  intro o k i n _ h
  unfold bald_macho_names.ObjectNames.get at h
  -- Both numbers in the table are 7.
  repeat obtain ⟨_, _, h⟩ := PartialLoop.bound h
  have h := MachoLiveNamed.index_ok h
  generalize UScalar.val _ = j at h
  match j with
  | 0 => cases h; rfl
  | 1 => cases h; rfl
  | j+2 => cases h

/-- **All that `offer_exact` and `first_is` assume holds for this object**, and of the two definitions the strong one stays, in atom 1. -/
theorem kept : ∃ t, offer written object 0#usize names [] = ok t ∧ t.Pairwise (place · < place ·) ∧ (∀ p, p ∈ t ↔ Offers (fun _ _ => 7) object 0 p) ∧
    t.foldl MachoLiveNamed.keep (fun _ => none) 7 = some ((0,1),false) := by
  obtain ⟨t, run⟩ := runs
  obtain ⟨new, is, mem, order⟩ := MachoLiveNamed.offer_exact (o := 0#usize) hears known ⟨by simp, by decide⟩ (fun _ _ h => by have h : ok false = ok _ := h; simpa using h.symm) run
  obtain rfl : t = new := by simpa using is
  have mem : ∀ p, p ∈ t ↔ Offers (fun _ _ => 7) object 0 p := by simpa using mem
  -- What the two rows offer.
  have both : ∀ p, Offers (fun _ _ => 7) object 0 p → p = (7,2^63,0,0) ∨ p = (7,1,0,1) := by
    rintro p ⟨k, y, s, ⟨hy, _⟩, hs, rfl⟩
    match k with
    | 0 => cases hy; cases hs; exact .inl (by decide)
    | 1 => cases hy; cases hs; exact .inr (by decide)
    | k+2 => cases hy
  have second : (7,1,0,1) ∈ t := (mem _).mpr ⟨1, strong, 1#u32, ⟨rfl, by decide, by decide, by decide, _, rfl, by decide⟩, rfl, by decide⟩
  refine ⟨t, run, order, mem, ?_⟩
  have := MachoLiveNamed.first_is order (fun p hp => by rcases both p ((mem p).mp hp) with rfl | rfl <;> decide) 7
  split at this
  · exact absurd rfl (this _ second)
  · rename_i a w e
    obtain ⟨p, hp, _, rfl, rfl, least⟩ := this
    have least := least _ second rfl
    rcases both p ((mem p).mp hp) with rfl | rfl
    · exact absurd least (by decide)
    · rw [e]; decide

/-- **All that `target_exact` assumes holds for the strong definition of a second object**, whose number is 2^32+1. That leads to atom 1 of object 1. -/
theorem found : ∃ r, bald_macho_live_definitions.target (slice [object, object]) 4294967297#u64 = ok (some r) ∧ UScalar.val r.1.object = 1 ∧ UScalar.val r.1.section = 1 := by
  obtain ⟨r, run⟩ : ∃ r, bald_macho_live_definitions.target (slice [object, object]) 4294967297#u64 = ok r := by
    obtain ⟨l, hl, lv⟩ := MachoLiveNamed.later
    have lb : l = 9223372036854775808#u64 := (UScalar.eq_equiv _ _).mpr (by rw [lv]; decide)
    subst lb
    have mask : (4294967297#u64 &&& ~~~9223372036854775808#u64 : Std.U64) = 4294967297#u64 := by decide
    have e1 := Straight.shr 4294967297#u64 32#i32 (by decide)
    have e2 := Straight.shrU64 4294967297#u64 32#i32 (by decide)
    have high : (⟨(4294967297#u64).bv >>> (32#i32).toNat⟩ : Std.U64) = 1#u64 := by decide
    have low : (UScalar.cast .U32 4294967297#u64 : Std.U32) = 1#u32 := by decide
    rw [high] at e1 e2
    have big : ¬(4294967297#u64 : Std.U64) = core.num.U64.MAX := by decide
    have o1 : (UScalar.cast .Usize 1#u64 : Std.Usize) = 1#usize := (UScalar.eq_equiv _ _).mpr (by simp)
    have s1 : (UScalar.cast .Usize 1#u32 : Std.Usize) = 1#usize := (UScalar.eq_equiv _ _).mpr (by simp)
    have obj : Slice.index_usize (slice [object, object]) 1#usize = ok object := by
      unfold Slice.index_usize
      rw [show (slice [object, object])[(1#usize : Std.Usize)]? = some object from (Slice.getElem?_Usize_eq _ _).trans rfl]
    have sec : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_ids.InputSectionId) object.sym_sect 1#usize = ok 1#u32 := picks rfl
    unfold bald_macho_live_definitions.target
    simp only [big, ite_false, hl, bind_ok, lift, bind_tc_ok, mask, e1, e2, o1, obj, low, s1, sec, bald_macho_ids.InputSectionId.index, bald_macho_ids.AtomId.from_indices_unchecked,
      (cut (k := 1#usize) (by simp)).1, (cut (k := 1#usize) (by simp)).2.1, bald_macho_ids.AtomId.new]
    exact ⟨_, rfl⟩
  obtain ⟨x, t, a, hx, ht, rfl, a1, a2⟩ := MachoLiveNamed.target_exact (d := ⟨1,1,7,1⟩) ⟨by decide, by decide⟩ (by decide) run
  cases hx; cases ht
  exact ⟨a, run, a1, a2⟩

#print axioms kept
#print axioms found
end MachoLiveNamedExample
