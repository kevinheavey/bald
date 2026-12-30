import LiteralText
import CliText

/-! Strings of Rust as texts of Lean, and sums that hold with and without overflow checks. -/
open Aeneas Aeneas.Std Result
namespace RustText

/-- A word as Rust reads it. -/
def Text (a : Str) (w : String) : Prop := alloc.string.String.Insts.CoreConvertFromShared0Str.from a = ok w

/-- The bytes of a text. -/
def bytes (w : String) : List Std.U8 := w.toByteArray.data.toList.map fun b => ⟨b.toBitVec⟩

theorem small {w : String} (h : w.toByteArray.size ≤ 64) : w.toByteArray.size ≤ U32.max := h.trans (by rw [U32.max_eq]; omega)

theorem bytes_inj {a b : String} (h : bytes a = bytes b) : a = b := by
  have inj : Function.Injective fun b : UInt8 => (⟨b.toBitVec⟩ : Std.U8) := by
    intro x y e
    exact UInt8.toBitVec_inj.mp (congrArg UScalar.bv e)
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (List.map_injective_iff.mpr inj h)))

theorem bytes_append (a b : String) : bytes (a ++ b) = bytes a ++ bytes b := by
  simp [bytes,String.toByteArray_append]

theorem toStr_bytes (w : String) (h) : Slice.val (toStr w h) = bytes w := LiteralText.toStr_val w h

private theorem whole (b : Std.U8) : (⟨b.val.toUInt8.toBitVec⟩ : Std.U8) = b := by
  apply UScalar.eq_of_val_eq
  have := b.hBounds
  simp only [UScalar.val,Nat.toUInt8,UInt8.toBitVec_ofNat']
  exact Nat.mod_eq_of_lt b.bv.isLt

private theorem back (b : UInt8) : (UScalar.val (⟨b.toBitVec⟩ : Std.U8)).toUInt8 = b := by
  simp [UScalar.val]

theorem text_iff {a : Str} {w : String} : Text a w ↔ Slice.val a = bytes w := by
  constructor
  · intro h
    unfold Text alloc.string.String.Insts.CoreConvertFromShared0Str.from at h
    split at h
    · rename_i x e
      simp only [ok.injEq] at h
      subst h
      simp only [String.fromUTF8?] at e
      split at e
      · simp only [Option.some.injEq] at e
        subst e
        simp only [bytes,String.fromUTF8,List.map_map,Function.comp_def,whole,List.map_id']
      · cases e
    · simp at h
  · intro h
    unfold Text alloc.string.String.Insts.CoreConvertFromShared0Str.from
    have key : (⟨(a.val.map fun b => b.val.toUInt8).toArray⟩ : ByteArray) = w.toByteArray := by
      apply ByteArray.ext
      simp only [h,bytes,List.map_map,Function.comp_def,back,List.map_id']
    have valid : String.fromUTF8? w.toByteArray = some w := by
      simp only [String.fromUTF8?,w.isValidUTF8,↓reduceDIte]
      rfl
    rw [key]
    simp only [valid]

theorem Text.lit {a : Str} {w : String} (t : Text a w) (h) : a = toStr w h :=
  Slice.ext _ _ ((text_iff.mp t).trans (toStr_bytes w h).symm)

theorem Text.eq {a : Str} {v w : String} (t : Text a v) (u : Text a w) : v = w :=
  bytes_inj ((text_iff.mp t).symm.trans (text_iff.mp u))

theorem strip (s p : Str) : core.str.Str.strip_prefix core.str.pattern.PatternStr s p =
    ok (if (Slice.val p).isPrefixOf (Slice.val s) then some (Str.dropBytes s (Slice.val p).length) else none) := by
  simp [core.str.Str.strip_prefix,core.str.pattern.width]

theorem cut {s : Str} {w x p : String} {h} (t : Text s w) (e : w = p ++ x) :
    ∃ r, core.str.Str.strip_prefix core.str.pattern.PatternStr s (toStr p h) = ok (some r) ∧ Text r x := by
  have v : Slice.val s = bytes p ++ bytes x := by rw [text_iff.mp t,e,bytes_append]
  refine ⟨_,(strip s _).trans (by rw [ite_eq_left]; rw [toStr_bytes,v]; exact List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)),?_⟩
  rw [text_iff,toStr_bytes]
  simp only [Str.dropBytes,Slice.from_val,v,List.drop_left]

/-- A prefix that already differs in the known part of the word. -/
theorem uncut {s : Str} {w x p q : String} {h} (t : Text s w) (e : w = q ++ x) (d : (bytes p).isPrefixOf (bytes q) = false)
    (d' : (bytes q).isPrefixOf (bytes p) = false) : core.str.Str.strip_prefix core.str.pattern.PatternStr s (toStr p h) = ok none := by
  rw [strip,ite_eq_right]
  rw [toStr_bytes,text_iff.mp t,e,bytes_append]
  intro k
  rcases List.prefix_or_prefix_of_prefix (List.isPrefixOf_iff_prefix.mp k) (List.prefix_append (bytes q) (bytes x)) with k | k
  · rw [List.isPrefixOf_iff_prefix.mpr k] at d; cases d
  · rw [List.isPrefixOf_iff_prefix.mpr k] at d'; cases d'

/-- Only an ASCII character has its byte first. -/
theorem first_byte {w : String} {k : Char} (small_ : k.val.toNat < 128) (h : (bytes w).head? = (bytes (String.singleton k)).head?) :
    ∃ x, w = String.singleton k ++ x := by
  have v (c : Char) : bytes (String.singleton c) = (String.utf8EncodeChar c).map fun b => ⟨b.toBitVec⟩ := by
    simp [bytes,String.toByteArray_singleton,List.utf8Encode_singleton]
  have num (n m : Nat) (b : n < 256) (b' : m < 256) (e : (⟨(UInt8.ofNat n).toBitVec⟩ : Std.U8) = ⟨(UInt8.ofNat m).toBitVec⟩) : n = m := by
    have := congrArg UScalar.val e
    simp only [UScalar.val] at this
    have q (n : Nat) (b : n < 256) : (UInt8.ofNat n).toBitVec.toNat = n := by simp; omega
    rw [q n b,q m b'] at this; exact this
  have right : (bytes (String.singleton k)).head? = some ⟨(UInt8.ofNat k.val.toNat).toBitVec⟩ := by
    rw [v]
    unfold String.utf8EncodeChar
    simp only
    rw [ite_eq_left (by omega)]
    rfl
  rw [right] at h
  cases e : w.toList with
  | nil =>
    have : w = "" := String.toList_inj.mp e
    subst this; cases h
  | cons c cs =>
    have e' : w = String.singleton c ++ String.ofList cs := String.toList_inj.mp (by simp [e])
    rw [e',bytes_append,v] at h
    have : c.val.toNat = k.val.toNat := by
      unfold String.utf8EncodeChar at h
      simp only at h
      split at h
      · simp only [List.map_cons,List.cons_append,List.head?_cons,Option.some.injEq] at h
        exact num _ _ (by omega) (by omega) h
      split at h
      · simp only [List.map_cons,List.cons_append,List.head?_cons,Option.some.injEq] at h
        have := num _ _ (by omega) (by omega) h; omega
      split at h
      · simp only [List.map_cons,List.cons_append,List.head?_cons,Option.some.injEq] at h
        have := num _ _ (by omega) (by omega) h; omega
      · simp only [List.map_cons,List.cons_append,List.head?_cons,Option.some.injEq] at h
        have := num _ _ (by omega) (by omega) h; omega
    have : c = k := Char.ext (UInt32.toNat_inj.mp this)
    subst this
    exact ⟨_,e'⟩

theorem ascii_prefix : ∀ {p : List Char} {w : String}, (∀ c ∈ p, c.val.toNat < 128) → (bytes (String.ofList p)).isPrefixOf (bytes w) = true → p.isPrefixOf w.toList = true
  | [], _, _, _ => by simp
  | c::cs, w, a, h => by
    have e : String.ofList (c::cs) = String.singleton c ++ String.ofList cs := String.toList_inj.mp (by simp)
    obtain ⟨r,h⟩ := List.isPrefixOf_iff_prefix.mp h
    have one : bytes (String.singleton c) ≠ [] := fun k => by
      have : String.singleton c = "" := bytes_inj (k.trans rfl)
      have := congrArg String.toList this
      simp at this
    have hd : (bytes w).head? = (bytes (String.singleton c)).head? := by
      rw [← h,e,bytes_append,List.append_assoc]
      cases q : bytes (String.singleton c) with
      | nil => exact absurd q one
      | cons => rfl
    obtain ⟨x,rfl⟩ := first_byte (a c List.mem_cons_self) hd
    rw [e,bytes_append,bytes_append,List.append_assoc,List.append_cancel_left_eq] at h
    have := ascii_prefix (fun c m => a c (List.mem_cons_of_mem _ m)) (List.isPrefixOf_iff_prefix.mpr ⟨r,h⟩)
    simp [this]

theorem Text.owned {a : Str} {w : String} (t : Text a w) : Str.Insts.AllocBorrowToOwnedString.to_owned a = ok w := t

theorem Text.full {a : Str} {w : String} (t : Text a w) (n : w ≠ "") : core.str.Str.is_empty a = ok false := by
  have : Slice.val a ≠ [] := fun e => n (bytes_inj ((text_iff.mp t).symm.trans e))
  simp only [core.str.Str.is_empty,ok.injEq]
  simpa using this

theorem adds {ty} (x y : UScalar ty) (h : x.val + y.val < 2^ty.numBits) : ∃ z : UScalar ty, x + y = ok z ∧ UScalar.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  have v : (UScalar.wrapping_add x y).val = x.val + y.val := by
    rw [UScalar.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalar.size] using h)
  refine ⟨_,?_,rfl,v⟩
  have := UScalar.add_equiv x y
  cases e : x + y <;> simp [e] at this
  · congr 1; exact UScalar.eq_of_val_eq (this.2.1.trans v.symm)
  · omega

theorem subs {ty} (x y : UScalar ty) (h : y.val ≤ x.val) : ∃ z : UScalar ty, x - y = ok z ∧ UScalar.wrapping_sub x y = z ∧ z.val = x.val - y.val := by
  have := x.hBounds
  have v : (UScalar.wrapping_sub x y).val = x.val - y.val := by
    rw [UScalar.wrapping_sub_val_eq]
    simp only [UScalar.size]
    rw [show x.val + (2^ty.numBits - y.val) = (x.val - y.val) + 2^ty.numBits by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_,?_,rfl,v⟩
  have := UScalar.sub_equiv x y
  cases e : x - y <;> simp [e] at this
  · congr 1; exact UScalar.eq_of_val_eq (by omega)
  · omega

theorem muls {ty} (x y : UScalar ty) (h : x.val * y.val < 2^ty.numBits) : ∃ z : UScalar ty, x * y = ok z ∧ UScalar.wrapping_mul x y = z ∧ z.val = x.val * y.val := by
  have v : (UScalar.wrapping_mul x y).val = x.val * y.val := by
    rw [UScalar.wrapping_mul_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalar.size] using h)
  refine ⟨_,?_,rfl,v⟩
  have := UScalar.mul_equiv x y
  rw [show UScalar.mul x y = x * y from rfl] at this
  cases e : x * y <;> simp [e] at this
  · congr 1; exact UScalar.eq_of_val_eq (this.2.1.trans v.symm)
  · simp only [UScalar.max] at this; omega

end RustText
