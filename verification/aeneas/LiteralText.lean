import Aeneas

/-! Two Rust string literals are equal exactly if they are the same text, which `simp` can then decide. -/
open Aeneas Aeneas.Std Result
namespace LiteralText

theorem toStr_val (a : String) (ha) : Slice.val (toStr a ha) = a.toByteArray.data.toList.map fun b => (⟨b.toBitVec⟩ : Std.U8) := by
  rw [← ByteArray.toList_eq_data]; simp [toStr]

theorem toStr_inj (a b : String) (ha hb) : toStr a ha = toStr b hb ↔ a = b := by
  constructor
  · intro h
    have h := congrArg Slice.val h
    rw [toStr_val,toStr_val] at h
    have inj : Function.Injective fun b : UInt8 => (⟨b.toBitVec⟩ : Std.U8) := by
      intro x y e
      exact UInt8.toBitVec_inj.mp (congrArg UScalar.bv e)
    exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (List.map_injective_iff.mpr inj h)))
  · rintro rfl; rfl

/-- Comparing two literals. -/
theorem same (a b : String) (ha hb) : core.str.traits.PartialEqStr.eq (toStr a ha) (toStr b hb) = ok (decide (a = b)) := by
  simp only [core.str.traits.PartialEqStr.eq,toStr_inj]

private theorem lower_bytes (xs : List Std.U8) :
    ∃ ys, xs.mapM core.num.U8.to_ascii_lowercase = ok ys ∧ ys.map (·.val) = xs.map core.str.lowerAscii := by
  have one (x : Std.U8) : ∃ y, core.num.U8.to_ascii_lowercase x = ok y ∧ y.val = core.str.lowerAscii x := by
    refine ⟨_,rfl,?_⟩
    have all : ∀ b : Fin 256, let c := BitVec.ofFin (w := 8) b
        (if c > 64#8 && c < 91#8 then c ||| 32#8 else c).toNat = if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat + 32 else c.toNat := by
      decide +kernel
    exact all x.bv.toFin
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨y,a,av⟩ := one x
    obtain ⟨ys,b,bv⟩ := ih
    refine ⟨y :: ys,?_,by simp [av,bv]⟩
    rw [List.mapM_cons,a]
    refine (bind_tc_ok _ _).trans ?_
    rw [b]
    exact bind_tc_ok _ _

/-- A word whose bytes in lower case spell a literal becomes that literal. The catalog models
`to_ascii_lowercase` by the first expression. -/
theorem lowered (v : Str) (t : String) (ht) (valid : (toStr t ht).utf8.IsValidUTF8)
    (h : (Slice.val v).map core.str.lowerAscii = (Slice.val (toStr t ht)).map (·.val)) :
    ∃ s : String, (do
      let bytes ← (Slice.val v).mapM core.num.U8.to_ascii_lowercase
      if h : bytes.length ≤ Usize.max then alloc.string.String.Insts.CoreConvertFromShared0Str.from (Slice.from bytes h)
      else fail .panic) = ok s ∧ alloc.string.String.Insts.CoreBorrowBorrowStr.borrow s = ok (toStr t ht) := by
  obtain ⟨ys,run,is⟩ := lower_bytes (Slice.val v)
  have same : ys = Slice.val (toStr t ht) :=
    (List.map_injective_iff.mpr (fun a b e => UScalar.eq_of_val_eq e)) (is.trans h)
  obtain ⟨s,own,back⟩ := Str.owned_borrow (toStr t ht) valid
  refine ⟨s,?_,back⟩
  have fits : ys.length ≤ Usize.max := by rw [same]; exact Slice.property _
  have whole : Slice.from ys fits = toStr t ht := Slice.ext _ _ (by rw [Slice.from_val,same])
  rw [run]
  refine (bind_tc_ok _ _).trans ?_
  rw [dite_eq_left fits,whole]
  exact own

end LiteralText
