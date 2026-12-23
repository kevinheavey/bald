import InputPatchRelocs
import StubBytes

/-! Moving a PC-relative field changes its stored displacement by the distance moved. A displacement that no
longer fits is refused, except in an eight-byte field, which wraps. -/
open Aeneas Aeneas.Std Result
namespace bald_input_patch_relocs
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The signed number in the first `n` bytes. -/
def number (n : Nat) (big : Bool) (l : List Std.U8) : Int :=
  Int.bmod (Stub.unsigned (if big then (l.take n).reverse else l.take n)) (2 ^ (8 * n))

theorem unsigned_lt (l : List Std.U8) : Stub.unsigned l < 2 ^ (8 * l.length) := by
  rw [← Stub.little]
  have := (BitVec.fromLEBytes (l.map Std.U8.bv)).isLt
  simpa using this

theorem unsigned_inj (xs ys : List Std.U8) (size : xs.length = ys.length) (h : Stub.unsigned xs = Stub.unsigned ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      simp only [Stub.unsigned] at h
      have := x.hBounds
      have := y.hBounds
      simp at *
      rw [UScalar.eq_of_val_eq (show x.val = y.val by omega),ih ys size (by omega)]
      simp

/-- The bytes that a word stores, least significant first. -/
def wire {w : Nat} (b : BitVec w) : List Std.U8 := b.toLEBytes.map (@UScalar.mk .U8)

theorem wire_take (n w : Nat) (b : BitVec w) (room : 8 * n ≤ w) :
    ((wire b).take n).length = n ∧ Stub.unsigned ((wire b).take n) = b.toNat % 2 ^ (8 * n) := by
  induction n generalizing w with
  | zero => simp [Stub.unsigned,Nat.mod_one]
  | succ n ih =>
    have some_ : 0 < w := by omega
    have cons : wire b = (⟨b.setWidth 8⟩ : Std.U8) :: wire ((b >>> 8).setWidth (w - 8)) := by
      rw [wire,BitVec.toLEBytes]; simp [some_,wire]
    obtain ⟨size,v⟩ := ih (w - 8) ((b >>> 8).setWidth (w - 8)) (by omega)
    rw [cons,List.take_succ_cons]
    refine ⟨by simp [size],?_⟩
    simp only [Stub.unsigned,v]
    have low : (⟨b.setWidth 8⟩ : Std.U8).val = b.toNat % 256 := by
      change (b.setWidth 8).toNat = _; simp
    have high : ((b >>> 8).setWidth (w - 8)).toNat = b.toNat / 256 := by
      have lt := b.isLt
      have : b.toNat / 256 < 2 ^ (w - 8) := by
        rw [Nat.div_lt_iff_lt_mul (by decide),show 256 = 2 ^ 8 from rfl,← Nat.pow_add,Nat.sub_add_cancel (by omega)]
        exact lt
      simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt this
    rw [low,high,show 8 * (n + 1) = 8 + 8 * n by omega,Nat.pow_add,Nat.mod_mul]
    try rfl

theorem castInt {m n : Nat} (h : m = n) (x : BitVec m) : (x.cast h).toInt = x.toInt := by
  subst n; rfl

theorem castNat {m n : Nat} (h : m = n) (x : BitVec m) : (x.cast h).toNat = x.toNat := by
  subst n; rfl

theorem le_toInt (l : List Std.U8) : (BitVec.fromLEBytes (l.map Std.U8.bv)).toInt = Int.bmod (Stub.unsigned l) (2 ^ (8 * l.length)) := by
  rw [BitVec.toInt_eq_toNat_bmod,Stub.little]; simp

theorem read16 (big : Bool) (a : Std.Array Std.U8 2#usize) (l : List Std.U8) (h : a.val = l.take 2) :
    (if big then core.num.I16.from_be_bytes a else core.num.I16.from_le_bytes a).val = number 2 big l := by
  have size : a.val.length = 2 := a.property
  cases big
  · change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 16).toInt = _
    rw [castInt,le_toInt,size,h]; rfl
  · change (((BitVec.fromLEBytes (a.val.map Std.U8.bv).reverse).cast (by simp)).cast (by simp) : BitVec 16).toInt = _
    rw [castInt,castInt,← List.map_reverse,le_toInt,List.length_reverse,size,h]; rfl

theorem read32 (big : Bool) (a : Std.Array Std.U8 4#usize) (l : List Std.U8) (h : a.val = l.take 4) :
    (if big then core.num.I32.from_be_bytes a else core.num.I32.from_le_bytes a).val = number 4 big l := by
  have size : a.val.length = 4 := a.property
  cases big
  · change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 32).toInt = _
    rw [castInt,le_toInt,size,h]; rfl
  · change (((BitVec.fromLEBytes (a.val.map Std.U8.bv).reverse).cast (by simp)).cast (by simp) : BitVec 32).toInt = _
    rw [castInt,castInt,← List.map_reverse,le_toInt,List.length_reverse,size,h]; rfl

theorem read64 (big : Bool) (a : Std.Array Std.U8 8#usize) (l : List Std.U8) (h : a.val = l.take 8) :
    (if big then core.num.I64.from_be_bytes a else core.num.I64.from_le_bytes a).val = number 8 big l := by
  have size : a.val.length = 8 := a.property
  cases big
  · change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 64).toInt = _
    rw [castInt,le_toInt,size,h]; rfl
  · change (((BitVec.fromLEBytes (a.val.map Std.U8.bv).reverse).cast (by simp)).cast (by simp) : BitVec 64).toInt = _
    rw [castInt,castInt,← List.map_reverse,le_toInt,List.length_reverse,size,h]; rfl

/-- A word whose bytes were swapped when needed, stored in eight bytes, reads back as itself. -/
theorem stored (n : Nat) (big : Bool) (v : BitVec (8 * n)) (w : BitVec (8 * n)) (pos : 8 * n ≤ 64)
    (is : if big then w.toNat = Stub.unsigned (wire v).reverse else w = v) :
    number n big (wire (w.setWidth 64)) = v.toInt := by
  obtain ⟨size,value⟩ := wire_take n 64 (w.setWidth 64) (by omega)
  have value : Stub.unsigned ((wire (w.setWidth 64)).take n) = w.toNat := by
    rw [value]; simp only [BitVec.toNat_setWidth]
    have := w.isLt
    have := Nat.pow_le_pow_right (n := 2) (by decide) pos
    rw [Nat.mod_eq_of_lt (a := w.toNat) (by omega),Nat.mod_eq_of_lt (by omega)]
  have own : (wire v).length = n := by simp [wire]; omega
  rw [number,BitVec.toInt_eq_toNat_bmod]
  cases big
  · have is : w = v := is
    subst is
    simp only [Bool.false_eq_true,ite_false,value]
  · have is : w.toNat = Stub.unsigned (wire v).reverse := is
    have same : (wire (w.setWidth 64)).take n = (wire v).reverse :=
      unsigned_inj _ _ (by simp only [size,List.length_reverse,own]) (by rw [value,is])
    obtain ⟨_,whole⟩ := wire_take n (8 * n) v (Nat.le_refl _)
    have trim : (wire v).take n = wire v := List.take_of_length_le (by omega)
    rw [trim,Nat.mod_eq_of_lt v.isLt] at whole
    simp only [ite_true,same,List.reverse_reverse,whole]

/-- How far a field's stored number moves. -/
def drift (t : RelocTransplant) : Int := t.old_offset.val - t.new_offset.val

theorem moves (t : RelocTransplant) : ∃ d : Std.I64,
    core.convert.num.FromI64U32.from t.old_offset - core.convert.num.FromI64U32.from t.new_offset = ok d ∧
    Std.I64.wrapping_sub (core.convert.num.FromI64U32.from t.old_offset) (core.convert.num.FromI64U32.from t.new_offset) = d ∧
    d.val = drift t ∧ -2 ^ 32 < d.val ∧ d.val < 2 ^ 32 := by
  have o : (core.convert.num.FromI64U32.from t.old_offset).val = t.old_offset.val := by simp
  have n : (core.convert.num.FromI64U32.from t.new_offset).val = t.new_offset.val := by simp
  have := t.old_offset.hBounds
  have := t.new_offset.hBounds
  simp only [UScalarTy.numBits] at *
  obtain ⟨d,r,w,v⟩ := Straight.minusI64 (core.convert.num.FromI64U32.from t.old_offset)
    (core.convert.num.FromI64U32.from t.new_offset) (by rw [o,n]; omega) (by rw [o,n]; omega)
  rw [o,n] at v
  exact ⟨d,r,w,v,by omega,by omega⟩

theorem chunk (n : Std.Usize) (s : Slice Std.U8) (room : n.val ≤ s.val.length) :
    ∃ a, core.slice.Slice.first_chunk n s = ok (some a) ∧ a.val = s.val.take n.val := by
  unfold core.slice.Slice.first_chunk
  split
  · exact ⟨_,rfl,by simp⟩
  · contradiction

theorem swap16 (v : Std.I16) : (core.num.I16.swap_bytes v).bv.toNat = Stub.unsigned (wire v.bv).reverse := by
  change (((BitVec.fromLEBytes (((core.num.I16.to_le_bytes v).val.map Std.U8.bv).reverse)).cast (by simp)).cast (by simp) : BitVec 16).toNat = _
  rw [castNat,castNat,← List.map_reverse,Stub.little]
  simp [core.num.I16.to_le_bytes,wire]

theorem swap32 (v : Std.U32) : (core.num.U32.swap_bytes v).bv.toNat = Stub.unsigned (wire v.bv).reverse := by
  change (((BitVec.fromLEBytes (((core.num.U32.to_le_bytes v).val.map Std.U8.bv).reverse)).cast (by simp)).cast (by simp) : BitVec 32).toNat = _
  rw [castNat,castNat,← List.map_reverse,Stub.little]
  simp [core.num.U32.to_le_bytes,wire]

theorem put (v : Std.U64) : (core.num.U64.to_le_bytes v).val = wire v.bv := by simp [core.num.U64.to_le_bytes,wire]

macro "step" h:term : tactic => `(tactic| refine (Straight.pass $h _).trans ?_)

/-- A two-byte field moves with its target fixed, or is refused when the new number does not fit. -/
theorem pc16_keeps_its_target (t : RelocTransplant) (bytes : Slice Std.U8) (big : Bool)
    (kind : t.reloc = .Pc .B2) (room : 2 ≤ bytes.val.length) :
    ∃ out, width.RelocTransplant.project_pc t bytes big = ok out ∧
      match out with
      | some field => number 2 big field.val = number 2 big bytes.val + drift t
      | none => ¬ (-2 ^ 15 ≤ number 2 big bytes.val + drift t ∧ number 2 big bytes.val + drift t < 2 ^ 15) := by
  obtain ⟨d,dr,dw,dv,lo,hi⟩ := moves t
  obtain ⟨a,first,av⟩ := chunk 2#usize bytes room
  have prior := read16 big a bytes.val av
  generalize p : (if big then core.num.I16.from_be_bytes a else core.num.I16.from_le_bytes a) = before at prior
  have pick : (if big = true then ok (core.num.I16.from_be_bytes a) else ok (core.num.I16.from_le_bytes a)) = ok before := by
    rw [← p]; cases big <;> rfl
  have wide : (core.convert.num.FromI64I16.from before).val = before.val := by simp
  have bl : -2 ^ 15 ≤ before.val ∧ before.val < 2 ^ 15 := before.hBounds
  obtain ⟨s,sr,sw,sv⟩ := Straight.plusI64 (core.convert.num.FromI64I16.from before) d
    (by rw [wide]; omega) (by rw [wide]; omega)
  rw [wide,prior,dv] at sv
  unfold width.RelocTransplant.project_pc
  simp only [kind]
  by_cases fits : -2 ^ 15 ≤ s.val ∧ s.val < 2 ^ 15
  · let v : Std.I16 := IScalar.ofIntCore s.val fits
    have conv : I16.Insts.CoreConvertTryFromI64TryFromIntError.try_from s = ok (.Ok v) := by
      unfold I16.Insts.CoreConvertTryFromI64TryFromIntError.try_from
      split
      · rfl
      · contradiction
    refine ⟨some (core.num.U64.to_le_bytes (core.convert.num.FromU64U16.from
      ⟨(if big then core.num.I16.swap_bytes v else v).bv⟩)),?_,?_⟩
    · step rfl; step rfl
      step (show _ = ok d by first | exact dr | exact congrArg ok dw)
      step first; step rfl; step pick; step rfl
      step (show _ = ok s by first | exact sr | exact congrArg ok sw)
      step conv; step rfl; step rfl
      step (show _ = ok (if big then core.num.I16.swap_bytes v else v) by cases big <;> rfl)
      step rfl
      first | rfl | (step rfl; first | rfl | (step rfl; rfl))
    · have same : v.bv.toInt = s.val := IScalar.ofInt_val_eq fits
      simp only
      rw [← sv,← same,put]
      refine stored 2 big v.bv (if big then core.num.I16.swap_bytes v else v).bv (by decide) ?_
      cases big
      · rfl
      · exact swap16 v
  · refine ⟨none,?_,by simp only; rw [← sv]; exact fits⟩
    have conv : I16.Insts.CoreConvertTryFromI64TryFromIntError.try_from s = ok (.Err ()) := by
      unfold I16.Insts.CoreConvertTryFromI64TryFromIntError.try_from
      split
      · contradiction
      · rfl
    step rfl; step rfl
    step (show _ = ok d by first | exact dr | exact congrArg ok dw)
    step first; step rfl; step pick; step rfl
    step (show _ = ok s by first | exact sr | exact congrArg ok sw)
    step conv; step rfl; step rfl
    rfl

/-- The same for a four-byte field. -/
theorem pc32_keeps_its_target (t : RelocTransplant) (bytes : Slice Std.U8) (big : Bool)
    (kind : t.reloc = .Pc .B4) (room : 4 ≤ bytes.val.length) :
    ∃ out, width.RelocTransplant.project_pc t bytes big = ok out ∧
      match out with
      | some field => number 4 big field.val = number 4 big bytes.val + drift t
      | none => ¬ (-2 ^ 31 ≤ number 4 big bytes.val + drift t ∧ number 4 big bytes.val + drift t < 2 ^ 31) := by
  obtain ⟨d,dr,dw,dv,lo,hi⟩ := moves t
  obtain ⟨a,first,av⟩ := chunk 4#usize bytes room
  have prior := read32 big a bytes.val av
  generalize p : (if big then core.num.I32.from_be_bytes a else core.num.I32.from_le_bytes a) = before at prior
  have pick : (if big = true then ok (core.num.I32.from_be_bytes a) else ok (core.num.I32.from_le_bytes a)) = ok before := by
    rw [← p]; cases big <;> rfl
  have wide : (core.convert.num.FromI64I32.from before).val = before.val := by simp
  have bl : -2 ^ 31 ≤ before.val ∧ before.val < 2 ^ 31 := before.hBounds
  obtain ⟨s,sr,sw,sv⟩ := Straight.plusI64 (core.convert.num.FromI64I32.from before) d
    (by rw [wide]; omega) (by rw [wide]; omega)
  rw [wide,prior,dv] at sv
  unfold width.RelocTransplant.project_pc
  simp only [kind]
  by_cases fits : -2 ^ 31 ≤ s.val ∧ s.val < 2 ^ 31
  · let i : Std.I32 := IScalar.ofIntCore s.val fits
    let v : Std.U32 := IScalar.hcast .U32 i
    have conv : bald_arithmetic.signed_word32 s = ok (some v) := by
      have inner : core.convert.num.TryFromI32I64.try_from s = ok (.Ok i) := by
        unfold core.convert.num.TryFromI32I64.try_from
        split
        · rfl
        · contradiction
      unfold bald_arithmetic.signed_word32
      step inner
      step rfl
      first | rfl | (step rfl; rfl)
    refine ⟨some (core.num.U64.to_le_bytes (core.convert.num.FromU64U32.from
      (if big then core.num.U32.swap_bytes v else v))),?_,?_⟩
    · step rfl; step rfl
      step (show _ = ok d by first | exact dr | exact congrArg ok dw)
      step first; step rfl; step pick; step rfl
      step (show _ = ok s by first | exact sr | exact congrArg ok sw)
      step conv; step rfl
      step (show _ = ok (if big then core.num.U32.swap_bytes v else v) by cases big <;> rfl)
      step rfl
      first | rfl | (step rfl; first | rfl | (step rfl; rfl))
    · have same : v.bv.toInt = s.val := by
        have bits : v.bv = i.bv := BitVec.signExtend_eq i.bv
        rw [bits]; exact IScalar.ofInt_val_eq fits
      simp only
      rw [← sv,← same,put]
      refine stored 4 big v.bv (if big then core.num.U32.swap_bytes v else v).bv (by decide) ?_
      cases big
      · rfl
      · exact swap32 v
  · refine ⟨none,?_,by simp only; rw [← sv]; exact fits⟩
    have conv : bald_arithmetic.signed_word32 s = ok none := by
      have inner : core.convert.num.TryFromI32I64.try_from s = ok (.Err ()) := by
        unfold core.convert.num.TryFromI32I64.try_from
        split
        · contradiction
        · rfl
      unfold bald_arithmetic.signed_word32
      step inner
      step rfl
      first | rfl | (step rfl; rfl)
    step rfl; step rfl
    step (show _ = ok d by first | exact dr | exact congrArg ok dw)
    step first; step rfl; step pick; step rfl
    step (show _ = ok s by first | exact sr | exact congrArg ok sw)
    step conv; step rfl
    rfl

/-- An eight-byte field always moves, modulo 2^64. -/
theorem pc64_keeps_its_target (t : RelocTransplant) (bytes : Slice Std.U8) (big : Bool)
    (kind : t.reloc = .Pc .B8) (room : 8 ≤ bytes.val.length) :
    ∃ field, width.RelocTransplant.project_pc t bytes big = ok (some field) ∧
      number 8 big field.val = Int.bmod (number 8 big bytes.val + drift t) (2 ^ 64) := by
  obtain ⟨d,dr,dw,dv,lo,hi⟩ := moves t
  obtain ⟨a,first,av⟩ := chunk 8#usize bytes room
  have prior := read64 big a bytes.val av
  generalize p : (if big then core.num.I64.from_be_bytes a else core.num.I64.from_le_bytes a) = before at prior
  have pick : (if big = true then ok (core.num.I64.from_be_bytes a) else ok (core.num.I64.from_le_bytes a)) = ok before := by
    rw [← p]; cases big <;> rfl
  let v := core.num.I64.wrapping_add before d
  have moved : v.bv.toInt = Int.bmod (number 8 big bytes.val + drift t) (2 ^ 64) := by
    rw [← prior,← dv]; exact BitVec.toInt_add before.bv d.bv
  have le : (core.num.I64.to_le_bytes v).val = wire v.bv := by simp [core.num.I64.to_le_bytes,wire]
  have be : (core.num.I64.to_be_bytes v).val = (wire v.bv).reverse := by simp [core.num.I64.to_be_bytes,wire,BitVec.toBEBytes]
  have own : (wire v.bv).length = 8 := by rw [← le]; exact (core.num.I64.to_le_bytes v).property
  have back : Stub.unsigned (wire v.bv) = v.bv.toNat := by
    obtain ⟨_,h⟩ := wire_take 8 64 v.bv (by decide)
    rw [List.take_of_length_le (by omega),Nat.mod_eq_of_lt v.bv.isLt] at h; exact h
  refine ⟨if big then core.num.I64.to_be_bytes v else core.num.I64.to_le_bytes v,?_,?_⟩
  · unfold width.RelocTransplant.project_pc
    simp only [kind]
    step rfl; step rfl
    step (show _ = ok d by first | exact dr | exact congrArg ok dw)
    step first; step rfl; step pick; step rfl
    cases big <;> (step rfl; rfl)
  · rw [← moved,BitVec.toInt_eq_toNat_bmod,← back,number]
    cases big
    · simp only [Bool.false_eq_true,ite_false,le]
      rw [List.take_of_length_le (by omega)]
    · simp only [ite_true,be]
      rw [List.take_of_length_le (by rw [List.length_reverse]; omega),List.reverse_reverse]

/-- Only a PC-relative field is moved, and only when all its bytes are there. -/
theorem other_fields_are_refused (t : RelocTransplant) (bytes : Slice Std.U8) (big : Bool)
    (h : match t.reloc with
      | .Pc .B2 => bytes.val.length < 2
      | .Pc .B4 => bytes.val.length < 4
      | .Pc .B8 => bytes.val.length < 8
      | _ => True) : width.RelocTransplant.project_pc t bytes big = ok none := by
  obtain ⟨d,dr,dw,_⟩ := moves t
  have short (n : Std.Usize) (h : bytes.val.length < n.val) : core.slice.Slice.first_chunk n bytes = ok none := by
    unfold core.slice.Slice.first_chunk
    split
    · omega
    · rfl
  unfold width.RelocTransplant.project_pc
  cases kind : t.reloc with
  | Pc w =>
    rw [kind] at h
    simp only
    step rfl; step rfl
    step (show _ = ok d by first | exact dr | exact congrArg ok dw)
    cases w
    · step (short 2#usize h); step rfl; rfl
    · step (short 4#usize h); step rfl; rfl
    · step (short 8#usize h); step rfl; rfl
  | _ => rfl

#print axioms pc16_keeps_its_target
#print axioms pc32_keeps_its_target
#print axioms pc64_keeps_its_target
#print axioms other_fields_are_refused
end bald_input_patch_relocs
