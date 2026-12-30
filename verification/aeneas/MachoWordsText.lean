import MachoWordsSkips
import CliText

/-! Words and their prefixes. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words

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

theorem Text.not {a : Str} {w : String} (t : Text a w) {names : List String} (n : w ∉ names) : Not a names := by
  rintro n' m h rfl
  exact n ((bytes_inj ((text_iff.mp t).symm.trans (toStr_bytes n' h))) ▸ m)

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

end bald_args_macho_words
