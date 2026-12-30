import MachoLiveNameCases
import PartialLoop
import MachoNameChoice

/-! The walk's own table of names (`Definitions`). Each object offers the names that it defines in its atoms, with numbers that put strong definitions
before weak ones (`Def.key`, as for the link's own table), and a name keeps the least. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_live_definitions
open PartialLoop (bound)
open MachoNameChoice (Def)
namespace MachoLiveNamed
set_option linter.unusedSimpArgs false
-- Only one of the two modes has an assertion.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Object := bald_macho_input.MachoObject (σ := σ)
abbrev Symbol := bald_macho_types.Nlist64

def external (y : Symbol) : Bool := y.n_type.val &&& 1 != 0
def inside (y : Symbol) : Bool := y.n_type.val &&& 0xe == 0xe
def stab (y : Symbol) : Bool := y.n_type.val &&& 0xe0 != 0
def weak (y : Symbol) : Bool := inside y && y.n_desc.val &&& 0x80 != 0

/-- Row `k` is a definition in an atom that other files can see. -/
def Counts (x : Object (σ := σ)) (k : Nat) (y : Symbol) : Prop :=
  x.symbols.val[k]? = some y ∧ stab y = false ∧ external y = true ∧ inside y = true ∧ ∃ t, x.sym_sect.val[k]? = some t ∧ UScalar.val t < x.sections.val.length

private theorem ok_injective {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-- One comparison tells the kind of a row. -/
theorem kind_is (y : Symbol) : y.n_type.val &&& 0xef = 0xf ↔ stab y = false ∧ external y = true ∧ inside y = true := by
  have small : y.n_type.val < 256 := by have := y.n_type.hBounds; simpa using this
  unfold stab external inside
  generalize y.n_type.val = n at small
  revert n
  decide +kernel

theorem index_ok {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x} (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  have h : Slice.index_usize v.slice i = ok x := h
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i e; cases ok_injective h; exact e

/-- The rows that count, and their atoms. Only link-time optimization makes copies that lose before (`never`). -/
theorem defines_exact {x : Object (σ := σ)} {k : Std.Usize} {y : Symbol} (at_ : x.symbols.val[k.val]? = some y)
    (never : ∀ k b, bald_macho_input.MachoObject.is_lto_weak_loser x k = ok b → b = false) {r} (run : defines x k y = ok r) :
    (r = none ∧ ¬Counts x k.val y) ∨ ∃ t, r = some t ∧ x.sym_sect.val[k.val]? = some t ∧ Counts x k.val y := by
  unfold defines at run
  have mask : (bald_macho_types.N_STAB ||| bald_macho_types.N_TYPE ||| bald_macho_types.N_EXT).val = 0xef := by
    unfold bald_macho_types.N_STAB bald_macho_types.N_TYPE bald_macho_types.N_EXT; rfl
  have want : (bald_macho_types.N_SECT ||| bald_macho_types.N_EXT).val = 0xf := by unfold bald_macho_types.N_SECT bald_macho_types.N_EXT; rfl
  have kind : (y.n_type &&& (bald_macho_types.N_STAB ||| bald_macho_types.N_TYPE ||| bald_macho_types.N_EXT) = bald_macho_types.N_SECT ||| bald_macho_types.N_EXT) ↔
      stab y = false ∧ external y = true ∧ inside y = true := by
    rw [UScalar.eq_equiv, UScalar.val_and, mask, want]; exact kind_is y
  simp only [lift, bind_ok, bind_tc_ok, bne_iff_ne] at run
  split at run
  · rename_i other
    cases ok_injective run
    exact .inl ⟨rfl, fun c => other (kind.mpr ⟨c.2.1, c.2.2.1, c.2.2.2.1⟩)⟩
  rename_i same_
  obtain ⟨h1, h2, h3⟩ := kind.mp (Decidable.not_not.mp same_)
  obtain ⟨t, ht, run⟩ := bound run
  have ht := index_ok ht
  simp only [bald_macho_ids.InputSectionId.index, bind_ok] at run
  have same : (UScalar.cast .Usize t : Std.Usize).val = t.val := by simp
  obtain ⟨b, hb, run⟩ := bound run
  have hb : b = true ↔ t.val < x.sections.val.length := by
    split at hb
    · rename_i lt
      obtain ⟨b4, h4, hb⟩ := bound hb
      cases never _ _ h4
      rw [← ok_injective hb]
      exact iff_of_true (by simp) (by have := lt; simpa [UScalar.lt_equiv, same] using this)
    · rename_i ge
      rw [← ok_injective hb]
      exact iff_of_false (by simp) fun lt => ge (by simpa [UScalar.lt_equiv, same] using lt)
  cases b with
  | false =>
    refine .inl ⟨by simpa [core.bool.Bool.then_some] using (ok_injective run).symm, ?_⟩
    rintro ⟨_, _, _, _, t', ht', lt⟩
    cases ht.symm.trans ht'
    exact Bool.noConfusion (hb.mpr lt)
  | true => exact .inr ⟨t, by simpa [core.bool.Bool.then_some] using (ok_injective run).symm, ht, at_, h1, h2, h3, t, ht, hb.mp rfl⟩

/-- What the table hears: a name, a number, and the object and section of an atom. -/
abbrev Heard := Nat × Nat × Nat × Nat

structure Hears {T : Type} (inst : Least T) (log : T → List Heard) : Prop where
  lower : ∀ t n x a t', inst.lower t n x a = ok t' → log t' = log t ++ [(n.val, x.val, UScalar.val a.object, UScalar.val a.section)]

theorem later : ∃ l, LATER = ok l ∧ l.val = 2^63 := by
  have e1 := Straight.shl 1#u64 63#i32 (by decide)
  have e2 := Straight.shlU64 1#u64 63#i32 (by decide)
  exact ⟨⟨(1#u64).bv <<< (63#i32).toNat⟩, by unfold LATER; simp only [e1, e2, lift], by decide⟩

/-- What object number `o` offers for row `k`. -/
def Offer (called : Nat → Nat → Nat) (x : Object (σ := σ)) (o k : Nat) (p : Heard) : Prop :=
  ∃ y t, Counts x k y ∧ x.sym_sect.val[k]? = some t ∧ p = (called o k, MachoNameChoice.key (!weak y) (o * 2^32 + k), o, UScalar.val t)

/-- And for all: its definitions, each with its name's number. -/
def Offers (called : Nat → Nat → Nat) (x : Object (σ := σ)) (o : Nat) (p : Heard) : Prop := ∃ k, Offer called x o k p

/-- Where the definition is, whether or not it is weak. -/
def place (p : Heard) : Nat := p.2.1 % 2^63

/-- The numbers of names. -/
def Called (names : bald_macho_names.ObjectNames) (called : Nat → Nat → Nat) : Prop := ∀ (o k : Std.Usize) i n,
  bald_macho_ids.InputSymbolId.from_indices_unchecked o k = ok i → bald_macho_names.ObjectNames.get names i = ok n → UScalar.val n = called o.val k.val

/-- Making an atom of its numbers. -/
theorem atom_exact {o s : Std.Usize} (few : o.val < 2^32 ∧ s.val < 2^32) {a} (run : bald_macho_ids.AtomId.from_indices_unchecked o s = ok a) :
    UScalar.val a.object = o.val ∧ UScalar.val a.section = s.val := by
  have cut : ∀ {i : Std.Usize}, i.val < 2^32 → (UScalar.cast .U32 i : Std.U32).val = i.val := fun {i} lt => by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using lt)
  unfold bald_macho_ids.AtomId.from_indices_unchecked at run
  obtain ⟨o1, h1, run⟩ := bound run
  obtain ⟨s1, h2, run⟩ := bound run
  have h1 : o1.val = o.val := by
    simp only [bald_macho_ids.ObjectId.from_usize_unchecked, lift, bind_ok, bind_tc_ok] at h1
    first
      | (rw [← ok_injective h1]; exact cut few.1)
      | (obtain ⟨_, _, h1⟩ := bound h1; rw [← ok_injective h1]; exact cut few.1)
  have h2 : s1.val = s.val := by
    simp only [bald_macho_ids.InputSectionId.from_usize_unchecked, lift, bind_ok, bind_tc_ok] at h2
    first
      | (rw [← ok_injective h2]; exact cut few.2)
      | (obtain ⟨_, _, h2⟩ := bound h2; rw [← ok_injective h2]; exact cut few.2)
  simp only [bald_macho_ids.AtomId.new] at run
  cases ok_injective run
  exact ⟨h1, h2⟩

omit [Foreign σ] [Calls σ] in
private theorem own (t : Std.U32) : (UScalar.cast .Usize t : Std.Usize).val = t.val ∧ t.val < 2^32 :=
  ⟨by simp, by have := t.hBounds; simpa using this⟩

theorem row_exact {T : Type} {inst : Least T} {log : T → List Heard} (hears : Hears inst log) {x : Object (σ := σ)} {o k : Std.Usize} {names called}
    (known : Called names called) (few : o.val < 2^31 ∧ k.val < 2^32) (never : ∀ k b, bald_macho_input.MachoObject.is_lto_weak_loser x k = ok b → b = false)
    {t t' : T} (run : offer_row inst x o k names t = ok t') :
    (log t' = log t ∧ ∀ p, ¬Offer called x o.val k.val p) ∨ ∃ p, log t' = log t ++ [p] ∧ ∀ q, Offer called x o.val k.val q ↔ q = p := by
  unfold offer_row at run
  obtain ⟨y, hy, run⟩ := bound run
  have hy := index_ok hy
  obtain ⟨r, hr, run⟩ := bound run
  rcases defines_exact hy never hr with ⟨rfl, no⟩ | ⟨s, rfl, hs, yes⟩
  · cases ok_injective run
    refine .inl ⟨rfl, ?_⟩
    rintro p ⟨y', _, c, _⟩
    cases hy.symm.trans c.1
    exact no c
  · refine .inr ⟨(called o.val k.val, MachoNameChoice.key (!weak y) (o.val * 2^32 + k.val), o.val, UScalar.val s), ?_, fun q => ⟨?_, ?_⟩⟩
    rotate_left
    · rintro ⟨y', s', c, hs', rfl⟩
      cases hy.symm.trans c.1
      cases hs.symm.trans hs'
      rfl
    · rintro rfl; exact ⟨y, s, yes, hs, rfl⟩
    obtain ⟨i, hi, run⟩ := bound run
    obtain ⟨n, hn, run⟩ := bound run
    obtain ⟨d, hd, run⟩ := bound run
    simp only [lift] at hd
    have hw : (d != 0#u16) = weak y := by
      rw [← ok_injective hd]
      unfold weak
      rw [yes.2.2.2.1, Bool.true_and, Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, UScalar.eq_equiv, UScalar.val_and]
      unfold bald_macho_types.N_WEAK_DEF; rfl
    generalize (d != 0#u16) = w at hw run
    obtain ⟨l, hl, run⟩ := bound run
    have hl : l.val = if w = true then 2^63 else 0 := by
      obtain ⟨l', e, v⟩ := later
      cases w with
      | true => simp only [ite_true, e] at hl; cases ok_injective hl; simpa using v
      | false => simp only [Bool.false_eq_true, ite_false] at hl; cases ok_injective hl; rfl
    simp only [bald_macho_ids.InputSectionId.index, bind_ok] at run
    obtain ⟨a, ha, run⟩ := bound run
    obtain ⟨ao, sec⟩ := atom_exact ⟨by have := few.1; omega, by rw [(own s).1]; exact (own s).2⟩ ha
    have e1 := Straight.shl (UScalar.cast .U64 o) 32#i32 (by decide)
    have e2 := Straight.shlU64 (UScalar.cast .U64 o) 32#i32 (by decide)
    simp only [bald_macho_names.NameId.index, bind_ok, lift, bind_tc_ok, e1, e2] at run
    rw [hears.lower _ _ _ _ _ run, ao, sec, (own s).1]
    refine congrArg (fun p => log t ++ [p]) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (UScalar.cast .Usize n : Std.Usize).val = _
      rw [← known o k i n hi hn]; simp
    · change ((l.bv ||| (o.bv.setWidth 64) <<< 32) ||| k.bv.setWidth 64).toNat = _
      have ov : o.bv.toNat = o.val := rfl
      have kv : k.bv.toNat = k.val := rfl
      have lv : l.bv.toNat = l.val := rfl
      have small : o.val * 2^32 + k.val < 2^63 := by omega
      have m1 : k.val % 2^64 = k.val := Nat.mod_eq_of_lt (Nat.lt_trans few.2 (by norm_num))
      have m2 : o.val % 2^64 = o.val := Nat.mod_eq_of_lt (Nat.lt_trans few.1 (by norm_num))
      have m3 : o.val * 2^32 % 2^64 = o.val * 2^32 := Nat.mod_eq_of_lt (lt_trans (Nat.mul_lt_mul_of_pos_right few.1 (by norm_num)) (by norm_num))
      have join := Nat.two_pow_add_eq_or_of_lt few.2 o.val
      rw [BitVec.or_assoc, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ov, kv, lv, Nat.shiftLeft_eq,
        m1, m2, m3, Nat.mul_comm o.val, ← join, Nat.mul_comm _ o.val, hl, hw]
      show _ = MachoNameChoice.key _ _
      unfold MachoNameChoice.key
      cases weak y with
      | false => simp
      | true =>
        have := Nat.two_pow_add_eq_or_of_lt small 1
        rw [Nat.mul_one] at this
        simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
        omega

omit [Calls σ] in
theorem offer_place {called : Nat → Nat → Nat} {x : Object (σ := σ)} {o k : Nat} {p : Heard} (few : o < 2^31 ∧ k < 2^32) (h : Offer called x o k p) : place p = o * 2^32 + k := by
  obtain ⟨y, _, _, _, rfl⟩ := h
  show MachoNameChoice.key _ _ % 2^63 = _
  unfold MachoNameChoice.key
  split <;> omega

theorem next_none {lo hi : Std.Usize} (h : ¬lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo, hi⟩ = ok (none, ⟨lo, hi⟩) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, h]

theorem next_some {lo hi : Std.Usize} (h : lo.val < hi.val) : ∃ j : Std.Usize, j.val = lo.val+1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo, hi⟩ = ok (some lo, ⟨j, hi⟩) := by
  obtain ⟨⟨a, b⟩, run, rfl, v, rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo, hi⟩ h)
  exact ⟨_, v, run⟩

/-- **What an object adds to the table**, in the order of its rows. -/
theorem offer_exact {T : Type} {inst : Least T} {log : T → List Heard} (hears : Hears inst log) {x : Object (σ := σ)} {o : Std.Usize} {names called}
    (known : Called names called) (few : o.val < 2^31 ∧ x.symbols.val.length ≤ 2^32)
    (never : ∀ k b, bald_macho_input.MachoObject.is_lto_weak_loser x k = ok b → b = false) {t t' : T} (run : offer inst x o names t = ok t') :
    ∃ new, log t' = log t ++ new ∧ (∀ p, p ∈ new ↔ Offers called x o.val p) ∧ new.Pairwise (place · < place ·) := by
  unfold offer offer_loop at run
  refine PartialLoop.returns_any
    (inv := fun s : core.ops.range.Range Std.Usize × T => s.1.«end».val = x.symbols.val.length ∧ s.1.start.val ≤ x.symbols.val.length ∧
      ∃ new, log s.2 = log t ++ new ∧ (∀ p, p ∈ new ↔ ∃ k < s.1.start.val, Offer called x o.val k p) ∧ new.Pairwise (place · < place ·))
    (post := fun t' => ∃ new, log t' = log t ++ new ∧ (∀ p, p ∈ new ↔ Offers called x o.val p) ∧ new.Pairwise (place · < place ·)) ?_ ?_ run
  · rintro ⟨it, s⟩ r ⟨last, le, new, now, mem, order⟩ step
    simp only [offer_loop.body] at step
    obtain ⟨⟨next, it'⟩, hn, step⟩ := bound step
    cases it with | mk lo hi =>
    dsimp only at last le now mem
    by_cases h : lo.val < hi.val
    · obtain ⟨j, hj, e⟩ := next_some h
      rw [e] at hn
      cases ok_injective hn
      obtain ⟨t1, row, step⟩ := bound step
      cases ok_injective step
      have row : offer_row inst x o lo names s = ok t1 := row
      have more : ∀ p, (∃ k < j.val, Offer called x o.val k p) ↔ (∃ k < lo.val, Offer called x o.val k p) ∨ Offer called x o.val lo.val p := by
        intro p
        constructor
        · rintro ⟨k, lt, h⟩
          rcases Nat.lt_or_ge k lo.val with old | new
          · exact .inl ⟨k, old, h⟩
          · obtain rfl : k = lo.val := by omega
            exact .inr h
        · rintro (⟨k, lt, h⟩ | h)
          · exact ⟨k, by omega, h⟩
          · exact ⟨lo.val, by omega, h⟩
      refine ⟨last, by dsimp only; omega, ?_⟩
      dsimp only
      rcases row_exact hears known ⟨few.1, by omega⟩ never row with ⟨same, no⟩ | ⟨p, same, one⟩
      · exact ⟨new, by rw [same, now], fun q => by rw [mem, more]; simp [no], order⟩
      · refine ⟨new ++ [p], by rw [same, now, List.append_assoc], fun q => by rw [List.mem_append, List.mem_singleton, mem, more, one], ?_⟩
        refine List.pairwise_append.mpr ⟨order, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        cases List.mem_singleton.mp hb
        obtain ⟨k, lt, h⟩ := (mem a).mp ha
        rw [offer_place ⟨few.1, by omega⟩ h, offer_place ⟨few.1, by omega⟩ ((one _).mpr rfl)]
        omega
    · rw [next_none h] at hn
      cases ok_injective hn
      cases ok_injective step
      refine ⟨new, now, fun p => ?_, order⟩
      rw [mem]
      refine ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, ?_, h⟩⟩
      obtain ⟨_, _, c, _⟩ := h
      have := (List.getElem?_eq_some_iff.mp c.1).1
      omega
  · exact ⟨by simp, by simp, [], by simp, fun p => by simp, .nil⟩

/-! ## The table of a single thread -/

omit [Foreign σ] [Calls σ] in
theorem better_exact {known : Option (bald_macho_ids.AtomId × Bool)} {weak b : Bool} (run : better known weak = ok b) :
    b = true ↔ known = none ∨ ∃ a, known = some (a, true) ∧ weak = false := by
  unfold better at run
  cases known with
  | none => cases ok_injective run; simp
  | some p =>
    obtain ⟨a, was⟩ := p
    cases was <;> cases weak <;> simp at run ⊢ <;> simp [← run]

open Classical in
/-- What the table keeps of a name, after hearing of a definition: an atom, and whether its definition is weak. -/
noncomputable def keep (s : Nat → Option ((Nat × Nat) × Bool)) (p : Heard) : Nat → Option ((Nat × Nat) × Bool) := fun n =>
  if n = p.1 ∧ (s n = none ∨ ∃ a, s n = some (a, true) ∧ p.2.1 < 2^63) then some (p.2.2, decide (2^63 ≤ p.2.1)) else s n

/-- **So the first strong definition stays, or else the first weak one: that with the least number.** -/
theorem first_is : ∀ {heard : List Heard}, heard.Pairwise (place · < place ·) → (∀ p ∈ heard, p.2.1 < 2^64) → ∀ n,
    match heard.foldl keep (fun _ => none) n with
    | none => ∀ p ∈ heard, p.1 ≠ n
    | some (a, w) => ∃ p ∈ heard, p.1 = n ∧ a = p.2.2 ∧ w = decide (2^63 ≤ p.2.1) ∧ ∀ q ∈ heard, q.1 = n → p.2.1 ≤ q.2.1 := by
  intro heard
  induction heard using List.reverseRecOn with
  | nil => intro _ _ n; simp
  | append_singleton heard e ih =>
    intro order few n
    obtain ⟨order, _, after⟩ := List.pairwise_append.mp order
    have ih := ih order (fun p hp => few p (List.mem_append_left _ hp)) n
    have fe := few e (by simp)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize heard.foldl keep (fun _ => none) = s at ih
    unfold keep
    by_cases same : n = e.1
    · subst same
      cases hs : s e.1 with
      | none =>
        rw [hs] at ih
        simp only [true_and, true_or, ite_true, hs]
        refine ⟨e, by simp, rfl, rfl, rfl, fun q hq qn => ?_⟩
        rcases List.mem_append.mp hq with h | h
        · exact absurd qn (ih q h)
        · cases List.mem_singleton.mp h; exact Nat.le_refl _
      | some v =>
        obtain ⟨a, w⟩ := v
        rw [hs] at ih
        obtain ⟨p, hp, pn, pa, pw, least⟩ := ih
        have pe := after p hp e (List.mem_singleton_self _)
        have fp := few p (List.mem_append_left _ hp)
        unfold place at pe
        by_cases wins : w = true ∧ e.2.1 < 2^63
        · rw [ite_eq_left ⟨rfl, .inr ⟨a, by rw [wins.1], wins.2⟩⟩]
          refine ⟨e, by simp, rfl, rfl, rfl, fun q hq qn => ?_⟩
          rcases List.mem_append.mp hq with h | h
          · have := least q h qn
            have : 2^63 ≤ p.2.1 := by rw [wins.1] at pw; exact of_decide_eq_true pw.symm
            omega
          · cases List.mem_singleton.mp h; exact Nat.le_refl _
        · rw [ite_eq_right (by rintro ⟨_, h | ⟨a', h, lt⟩⟩ <;> cases h; exact wins ⟨rfl, lt⟩)]
          refine ⟨p, List.mem_append_left _ hp, pn, pa, pw, fun q hq qn => ?_⟩
          rcases List.mem_append.mp hq with h | h
          · exact least q h qn
          · cases List.mem_singleton.mp h
            cases w with
            | true => have : ¬e.2.1 < 2^63 := fun h => wins ⟨rfl, h⟩; have : 2^63 ≤ p.2.1 := of_decide_eq_true pw.symm; omega
            | false => have : ¬2^63 ≤ p.2.1 := of_decide_eq_false pw.symm; omega
    · rw [ite_eq_right fun h => same h.1]
      cases hs : s n with
      | none =>
        rw [hs] at ih
        intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact ih p h
        · cases List.mem_singleton.mp h; exact Ne.symm same
      | some v =>
        obtain ⟨a, w⟩ := v
        rw [hs] at ih
        obtain ⟨p, hp, pn, pa, pw, least⟩ := ih
        refine ⟨p, List.mem_append_left _ hp, pn, pa, pw, fun q hq qn => ?_⟩
        rcases List.mem_append.mp hq with h | h
        · exact least q h qn
        · cases List.mem_singleton.mp h; exact absurd qn.symm same

/-! ## The table of several threads -/

omit [Calls σ] in
/-- **The atom at a position**, for the key of a definition. -/
theorem target_exact {objects : Slice (Object (σ := σ))} {d : Def} (few : d.object+1 < 2^31 ∧ d.symbol < 2^32) {v : Std.U64} (is : v.val = d.key) {r}
    (run : bald_macho_live_definitions.target objects v = ok r) : ∃ x t a, objects.val[d.object]? = some x ∧ x.sym_sect.val[d.symbol]? = some t ∧ r = some a ∧
      UScalar.val a.1.object = d.object ∧ UScalar.val a.1.section = UScalar.val t := by
  unfold bald_macho_live_definitions.target at run
  have small : d.place < 2^63 - 2^32 := by unfold Def.place; omega
  have key : d.key < 2^64 - 1 ∧ d.key % 2^63 = d.place := by unfold Def.key MachoNameChoice.key; split <;> omega
  have ne : ¬v = core.num.U64.MAX := fun e => by
    have : v.val = 2^64-1 := by rw [e]; rfl
    omega
  rw [ite_eq_right ne] at run
  obtain ⟨l, hl, run⟩ := bound run
  obtain ⟨l', e, lv⟩ := later
  cases ok_injective (hl.symm.trans e)
  have clear : (v &&& ~~~ l).val = d.place := by
    have lb : l.bv = 0x8000000000000000#64 := BitVec.eq_of_toNat_eq (by change l.val = _; rw [lv]; rfl)
    change (v.bv &&& ~~~ l.bv).toNat = _
    rw [BitVec.toNat_and, show (~~~ l.bv).toNat = 2^63-1 by rw [lb]; decide, Nat.and_two_pow_sub_one_eq_mod]
    change v.val % 2^63 = _
    rw [is]; exact key.2
  generalize gp : v &&& ~~~ l = p at clear
  have wide : (2:Nat)^32 ≤ 2^UScalarTy.Usize.numBits := by rcases System.Platform.numBits_eq with e | e <;> simp [e]
  have e1 := Straight.shr p 32#i32 (by decide)
  have e2 := Straight.shrU64 p 32#i32 (by decide)
  simp only [lift, bind_ok, bind_tc_ok, gp, e1, e2, bald_macho_ids.InputSectionId.index] at run
  have ho : (UScalar.cast .Usize (⟨p.bv >>> (32#i32).toNat⟩ : Std.U64) : Std.Usize).val = d.object := by
    rw [UScalar.cast_val_eq]
    change (p.bv >>> 32).toNat % _ = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change p.val / 2^32 % _ = _
    rw [clear, show d.place / 2^32 = d.object by unfold Def.place; omega]
    exact Nat.mod_eq_of_lt (by omega)
  have hs : (UScalar.cast .Usize (UScalar.cast .U32 p) : Std.Usize).val = d.symbol := by
    rw [UScalar.cast_val_eq, UScalar.cast_val_eq, clear]
    simp only [UScalarTy.U32_numBits_eq]
    rw [show d.place % 2^32 = d.symbol by unfold Def.place; omega]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨x, hx, run⟩ := bound run
  have hx : objects.val[d.object]? = some x := by
    unfold Slice.index_usize at hx
    split at hx
    · simp at hx
    · rename_i e; rw [← ok_injective hx, ← ho]; exact (Slice.getElem?_Usize_eq objects _).symm.trans e
  obtain ⟨t, ht, run⟩ := bound run
  have ht := index_ok ht
  rw [hs] at ht
  obtain ⟨a, ha, run⟩ := bound run
  refine ⟨x, t, _, hx, ht, (ok_injective run).symm, ?_⟩
  obtain ⟨ao, sec⟩ := atom_exact ⟨by rw [ho]; omega, by rw [(own t).1]; exact (own t).2⟩ ha
  exact ⟨ao.trans ho, sec.trans (own t).1⟩

omit [Calls σ] in
theorem target_none {objects : Slice (Object (σ := σ))} {v : Std.U64} (is : v.val = 2^64-1) {r} (run : bald_macho_live_definitions.target objects v = ok r) : r = none := by
  unfold bald_macho_live_definitions.target at run
  have : v = core.num.U64.MAX := UScalar.eq_of_val_eq (by rw [is]; rfl)
  rw [this, ite_eq_left rfl] at run
  exact (ok_injective run).symm

#print axioms offer_exact
#print axioms better_exact
#print axioms first_is
#print axioms target_exact
end MachoLiveNamed
