import WasmLinkValidFields

/-! What an engine reads in a function body after a linker has filled in its fields. See `body_moved`. -/
namespace WasmLink.Meaning
open CoreLink

theorem toList_data (b : ByteArray) : b.toList = b.data.toList := by
  have loop : ∀ n i (r : List UInt8), b.size-i = n → ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro n
    induction n with
    | zero =>
      intro i r h
      unfold ByteArray.toList.loop
      rw [ite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega), List.append_nil]
    | succ n ih =>
      intro i r h
      have hi : i < b.data.toList.length := by simp; omega
      unfold ByteArray.toList.loop
      rw [ite_eq_left (by omega), ih _ _ (by omega), List.drop_eq_getElem_cons hi, List.reverse_cons, List.append_assoc]
      congr 2
      simp only [List.singleton_append, List.cons.injEq, and_true, Array.getElem_toList]
      change b.data[i]! = _
      exact getElem!_pos ..
  exact (loop _ 0 [] rfl).trans (by simp)

/-! ## Numbers -/

theorem uleb_takes : ∀ {bits k s v}, uleb k s = some (v, []) → v < 2^bits → k ≤ (bits+6)/7 → Takes (getUnsigned bits) s v := by
  intro bits
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    intro k s v h fits le
    match k, s, h with
    | k+1, c::s, h =>
      simp only [uleb] at h
      unfold getUnsigned
      split at h
      · rename_i small
        cases h
        refine (Takes.byte c).bind_pure ?_
        simp only [small, ite_true, Get.check, fits, decide_true]
        rfl
      · rename_i large
        simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
        obtain ⟨w, _, h, rfl, rfl⟩ := h
        have wide : ¬ bits ≤ 7 := by
          intro small
          have : k = 0 := by omega
          subst this
          simp [uleb] at h
        have power : 2^bits = 128*2^(bits-7) := by
          rw [show (128 : Nat) = 2^7 from rfl, ← Nat.pow_add]; congr 1; omega
        refine (Takes.byte c).bind (s := [c]) ?_
        simp only [large, ite_false, wide, dite_false]
        exact (ih (bits-7) (by omega) h (by omega) (by omega)).bind_pure rfl
    | 0, _, h => simp [uleb] at h
    | _+1, [], h => simp [uleb] at h

theorem sleb_takes : ∀ {bits k s} {v : Int}, sleb k s = some (v, []) → -2^(bits-1) ≤ v ∧ v < 2^(bits-1) → k ≤ (bits+6)/7 → Takes (getSigned bits) s v := by
  intro bits
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    intro k s v h fits le
    match k, s, h with
    | k+1, c::s, h =>
      simp only [sleb] at h
      unfold getSigned
      split at h
      · rename_i small
        cases h
        refine (Takes.byte c).bind_pure ?_
        simp only [show c.toNat < 128 by omega, small, ite_true, Get.check, fits, decide_true, and_self]
        rfl
      · split at h
        · rename_i neg small
          cases h
          refine (Takes.byte c).bind_pure ?_
          simp only [small, neg, ite_true, ite_false, Get.check, fits, decide_true, and_self]
          rfl
        · rename_i _ large
          simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
          obtain ⟨w, _, h, rfl, rfl⟩ := h
          have wide : ¬ bits ≤ 7 := by
            intro small
            have : k = 0 := by omega
            subst this
            simp [sleb] at h
          have power : (2 : Int)^(bits-1) = 128*2^(bits-7-1) := by
            rw [show (128 : Int) = 2^7 from rfl, ← Int.pow_add]; congr 1; omega
          refine (Takes.byte c).bind (s := [c]) ?_
          simp only [large, ite_false, wide, dite_false]
          refine (ih (bits-7) (by omega) h (by have := c.toNat_lt; omega) (by omega)).bind_pure ?_
          congr 1
          omega
    | 0, _, h => simp [sleb] at h
    | _+1, [], h => simp [sleb] at h

/-- A number that is not negative reads the same without its sign. -/
theorem signed_unsigned : ∀ {bits b p} {i : Int} {q}, bits%7 ≠ 0 → getSigned (bits+1) b p = .ok (i, q) → 0 ≤ i →
    getUnsigned bits b p = .ok (i.toNat, q) := by
  intro bits
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    intro b p i q odd h pos
    unfold getSigned at h
    unfold getUnsigned
    rw [get_bind] at h ⊢
    obtain ⟨c, m, hc, h⟩ := h
    refine ⟨c, m, hc, ?_⟩
    dsimp only at h ⊢
    split at h
    · rename_i small
      obtain ⟨_, _, h, k⟩ := get_bind.mp h
      obtain ⟨test, e⟩ := get_check.mp h
      cases e
      cases get_pure.mp k
      simp only [decide_eq_true_eq, Nat.add_sub_cancel] at test
      rw [ite_eq_left small, get_bind]
      split at pos <;> rename_i sign
      · simp only [sign, ite_true] at test ⊢
        exact ⟨(), _, get_check.mpr ⟨by simpa using (by exact_mod_cast test.2 : c.toNat < 2^bits), rfl⟩, rfl⟩
      · omega
    · rename_i large
      split at h
      · simp [Get.fail] at h
      · rename_i wide
        obtain ⟨w, _, h, k⟩ := get_bind.mp h
        cases get_pure.mp k
        have deep : 7 < bits := by omega
        rw [show bits+1-7 = bits-7+1 by omega] at h
        have below := c.toNat_lt
        have := ih (bits-7) (by omega) (by omega) h (by omega)
        rw [ite_eq_right large, dite_eq_right (by omega), get_bind]
        refine ⟨_, _, this, ?_⟩
        rw [get_pure]
        congr 1
        omega

/-! ## Steps through both bodies -/

theorem Same.above {code start input fixups output values} (h : Same code start input fixups output values) :
    fixups.head?.all (start ≤ ·.offset) = true := by
  cases h with
  | rest | room => rfl
  | field at_ => simp [at_]

/-- Bytes before the next field are the same in the output. -/
theorem Same.skip {start fixups output values} {s r : Bytes} (h : Same true start (s++r) fixups output values) (more : r ≠ [])
    (clear : fixups.head?.all (start+s.length ≤ ·.offset) = true) :
    ∃ output', output = s++output' ∧ Same true (start+s.length) r fixups output' values := by
  generalize whole : s++r = input at h
  cases h with
  | rest => subst whole; exact ⟨r, rfl, .rest⟩
  | room on =>
    rcases List.eq_nil_or_concat r with rfl | ⟨r', c, rfl⟩
    · exact absurd rfl more
    · rw [List.concat_eq_append, ← List.append_assoc] at whole
      obtain ⟨rfl, e⟩ := List.append_inj' whole rfl
      cases e
      rename_i n
      exact ⟨r'++Meaning.room n++[0x0b], by simp only [List.append_assoc], by rw [List.concat_eq_append]; exact Same.room on⟩
  | @field _ was value input fixups output values fx gap old new f at_ kind read write signed rest =>
    simp only [List.head?_cons, Option.all_some, decide_eq_true_eq] at clear
    obtain ⟨gap', rfl⟩ : ∃ g, gap = s++g := by
      rw [List.append_assoc, List.append_eq_append_iff] at whole
      rcases whole with ⟨g, h, _⟩ | ⟨g, h, _⟩
      · exact ⟨g, h⟩
      · have := congrArg List.length h
        rw [List.length_append] at this
        have : g = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this
        exact ⟨[], by simpa using h.symm⟩
    simp only [List.append_assoc, List.append_cancel_left_eq] at whole
    subst whole
    refine ⟨gap'++new++output, by simp, ?_⟩
    rw [← List.append_assoc]
    refine .field (by rw [at_, List.length_append, Nat.add_assoc]) kind read write (fun k o => signed k ?_) rest
    unfold opens at o ⊢
    cases gap' with
    | nil => simp at o
    | cons c g =>
      rw [List.getLast?_append, List.getLast?_cons]
      rw [List.getLast?_cons] at o
      exact o

/-- What stands at the next field. -/
theorem Same.next {start input fx fixups output values} (h : Same true start input (fx::fixups) output values) (at_ : fx.offset = start) :
    ∃ f old new input' output' was value values', input = old++input' ∧ output = new++output' ∧ values = (fx, value)::values' ∧
      (field? fx.kind).map (·.1) = some f ∧ f.read old = some (was, []) ∧ f.read new = some (value, []) ∧
      Same true (start+old.length) input' fixups output' values' := by
  cases h with
  | @field _ was value input _ output values _ gap old new f here kind read write _ rest =>
    have : gap = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨f, old, new, input, output, was, value, values, by simp, by simp, rfl, kind, read, write, at_ ▸ rest⟩

/-- The input's body at `p`, what is left of its relocations, the output's body at `p'` and the values that follow. -/
structure Reach (b b' : ByteArray) (p p' : Nat) (fs : List Fixup) (vals : List (Fixup × Nat)) : Prop where
  low : p ≤ b.size
  low' : p' ≤ b'.size
  same : Same true p (left b p) fs (left b' p') vals

/-- The next relocation is not before `q`. -/
def Clear (fs : List Fixup) (q : Nat) : Prop := fs.head?.all (q ≤ ·.offset) = true

theorem Clear.mono (h : Clear fs q) (le : p ≤ q) : Clear fs p := by
  cases fs with
  | nil => rfl
  | cons f fs => simp only [Clear, List.head?_cons, Option.all_some, decide_eq_true_eq] at h ⊢; omega

/-- A reader that meets no field reads the same in both. -/
theorem Reach.skip {b b' p p' fs vals} {g : Get α} (h : Reach b b' p p' fs vals) (l : Local g) (r : g b p = .ok (v, q)) (more : q < b.size)
    (clear : Clear fs q) : ∃ q', g b' p' = .ok (v, q') ∧ Reach b b' q q' fs vals ∧ p ≤ q := by
  obtain ⟨s, e, rfl, ts⟩ := l _ _ _ _ r
  obtain ⟨out, e', same⟩ := Same.skip (e ▸ h.same) (fun z => by
    have := left_length (b := b) (p := p+s.length)
    rw [z] at this
    simp at this
    omega) clear
  exact ⟨_, ts b' p' out h.low' e', ⟨by omega, left_step h.low' e', by rw [left_append e']; exact same⟩, by omega⟩

/-- A field is read as the number that the linker wrote. -/
theorem Reach.field {b b' p p' fs vals} {fx : Fixup} (h : Reach b b' p p' (fx::fs) vals) (at_ : fx.offset = p) :
    ∃ f old new was value vals', (field? fx.kind).map (·.1) = some f ∧ f.read old = some (was, []) ∧ f.read new = some (value, []) ∧
      vals = (fx, value)::vals' ∧ left b p = old++left b (p+old.length) ∧ left b' p' = new++left b' (p'+new.length) ∧
      Reach b b' (p+old.length) (p'+new.length) fs vals' := by
  obtain ⟨f, old, new, i, o, was, value, vals', ei, eo, rfl, kind, read, write, same⟩ := h.same.next at_
  have ei' := left_append ei
  have eo' := left_append eo
  exact ⟨f, old, new, was, value, vals', kind, read, write, rfl, by rw [ei', ei], by rw [eo', eo],
    left_step h.low ei, left_step h.low' eo, by rw [ei', eo']; exact same⟩

theorem read_uleb {bits s v} (h : Format.read ⟨.uleb, bits⟩ s = some (v, [])) : uleb ((bits+6)/7) s = some (v, []) ∧ v < 2^bits := by
  simp only [Format.read, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨w, r, h, k⟩ := h
  split at k <;> cases k
  exact ⟨h, ‹_›⟩

theorem read_sleb {bits s v} (h : Format.read ⟨.sleb, bits⟩ s = some (v, [])) :
    ∃ w : Int, sleb ((bits+6)/7) s = some (w, []) ∧ -2^(bits-1) ≤ w ∧ w < 2^(bits-1) := by
  simp only [Format.read, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨w, r, h, k⟩ := h
  split at k <;> cases k
  exact ⟨w, h, ‹_›⟩

/-- An index with a relocation. -/
theorem Reach.index {b b' p p' fs vals} {fx : Fixup} (h : Reach b b' p p' (fx::fs) vals) (at_ : fx.offset = p)
    (kind : (field? fx.kind).map (·.1) = some ⟨.uleb, 32⟩) (r : Decode.u32 b p = .ok (n, q)) :
    ∃ n' q' vals', vals = (fx, n')::vals' ∧ Decode.u32 b' p' = .ok (n', q') ∧ Reach b b' q q' fs vals' := by
  obtain ⟨f, old, new, was, value, vals', kf, read, write, ev, ei, eo, next⟩ := h.field at_
  cases kf.symm.trans kind
  obtain ⟨read, fits⟩ := read_uleb read
  obtain ⟨write, fits'⟩ := read_uleb write
  have input := uleb_takes (bits := 32) read fits (Nat.le_refl _) b p _ h.low ei
  have output := uleb_takes (bits := 32) write fits' (Nat.le_refl _) b' p' _ h.low' eo
  cases (show getUnsigned 32 b p = _ from r).symm.trans input
  exact ⟨value, _, vals', ev, output, next⟩

end WasmLink.Meaning
