import MachoChainedWords
import MachoStore

/-! The distance from a fixup to the next on its page, and storing a word. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le put)
open MachoStore (whole)
namespace bald_macho_chained.MachoChainedSteps
open MachoOctets (step)
set_option linter.unusedSimpArgs false

theorem widen (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h])

theorem narrow (x : Std.U64) (h : x.val ≤ Std.Usize.max) : (UScalar.cast .Usize x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
    have : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
    simp only [Std.Usize.max,Std.Usize.numBits] at h
    omega)

def stride (arm : Bool) : Nat := if arm then 8 else 4

/-- The next fixup on the page is at least a word away and a multiple of the
stride. Nothing follows if the next one is on another page. -/
theorem strides {offset start left n : Std.U64} {next : Option bald_macho_chain_encoding.Fixup} {arm : Bool}
    (after : start.val ≤ offset.val) (inside : offset.val - start.val < left.val) (small : left.val < 2 ^ 63)
    (order : ∀ g ∈ next, offset.val ≤ g.offset.val)
    (run : pages.strides offset next start left arm = ok (.Ok n)) :
    offset.val - start.val + 8 ≤ left.val ∧
    ((n.val = 0 ∧ ∀ g ∈ next, left.val ≤ g.offset.val - start.val) ∨
     (∃ g ∈ next, g.offset.val - start.val < left.val ∧ offset.val + 8 ≤ g.offset.val ∧
      (g.offset.val - offset.val) % stride arm = 0 ∧ n.val = (g.offset.val - offset.val) / stride arm ∧ n.val ≠ 0)) := by
  obtain ⟨d,sub,wsub,hd⟩ := Straight.minus64 offset start after
  obtain ⟨e,add,wadd,he⟩ := Straight.plus64 d 8#u64 (by scalar_tac)
  have he : e.val = d.val + 8 := he
  unfold pages.strides at run
  simp only [sub,wsub,add,wadd,lift,bind_ok] at run
  split at run
  · simp at run
  rename_i fits
  have fits : ¬ left.val < e.val := fits
  refine ⟨by omega,?_⟩
  cases next with
  | none =>
    obtain rfl : 0#u64 = n := by simpa using run
    exact .inl ⟨rfl,by simp⟩
  | some g =>
    have up := order g rfl
    obtain ⟨a,sub,wsub,ha⟩ := Straight.minus64 g.offset start (by omega)
    obtain ⟨b,sub',wsub',hb⟩ := Straight.minus64 g.offset offset up
    simp only [sub,wsub,sub',wsub',bind_ok] at run
    split at run
    · rename_i far
      have far : left.val ≤ a.val := far
      obtain rfl : 0#u64 = n := by simpa using run
      exact .inl ⟨rfl,by rintro _ ⟨⟩; omega⟩
    rename_i near
    have near : ¬ left.val ≤ a.val := near
    refine .inr ⟨g,rfl,by omega,?_⟩
    have go : ∀ s : Std.U64, s.val = stride arm → (do
        if b < 8#u64 then ok (.Err (.Stride offset g.offset s)) else do
          let m ← core.num.U64.is_multiple_of b s
          if m then do let q ← b / s; ok (.Ok q) else ok (.Err (.Stride offset g.offset s)) :
          Result (core.result.Result Std.U64 SharedTypes.bald_macho_chain_encoding.error.ChainError)) = ok (.Ok n) →
        offset.val + 8 ≤ g.offset.val ∧ (g.offset.val - offset.val) % stride arm = 0 ∧
          n.val = (g.offset.val - offset.val) / stride arm ∧ n.val ≠ 0 := by
      intro s hs run
      have pos : s.val ≠ 0 := by rw [hs]; cases arm <;> decide
      split at run
      · simp at run
      rename_i long
      have long : ¬ b.val < 8 := long
      obtain ⟨m,h,run⟩ := step run
      cases m
      · simp at run
      obtain ⟨q,div,run⟩ := step run
      obtain rfl : q = n := by simpa using run
      obtain ⟨q',div',hq⟩ := UScalar.div_spec b pos
      rw [div] at div'
      obtain rfl := by simpa using div'
      have whole : b.val % s.val = 0 := by
        simpa [core.num.U64.is_multiple_of,UScalar.is_multiple_of] using h
      rw [hs] at hq whole
      rw [hb] at hq whole long
      refine ⟨by omega,whole,hq,?_⟩
      rw [hq]
      exact Nat.div_ne_zero_iff.mpr ⟨by cases arm <;> decide,by cases arm <;> simp only [stride] <;> simp <;> omega⟩
    cases arm
    · exact go 4#u64 rfl (by simpa using run)
    · exact go 8#u64 rfl (by simpa using run)

theorem store {image image' : Slice Std.U8} {span : bald_macho_chain_encoding.SegmentSpan} {offset w : Std.U64}
    (after : span.offset.val ≤ offset.val) (run : pages.store image span offset w = ok (.Ok (),image')) :
    image'.val.length = image.val.length ∧
    offset.val - span.offset.val + span.file_offset.val + 8 ≤ image.val.length ∧
    whole image' = put (whole image) (offset.val - span.offset.val + span.file_offset.val) (le 8 w.val) := by
  obtain ⟨d,sub,wsub,hd⟩ := Straight.minus64 offset span.offset after
  unfold pages.store at run
  simp only [sub,wsub,lift,bind_ok] at run
  have sum := Std.U64.checked_add_bv_spec d span.file_offset
  revert sum
  cases h : U64.checked_add d span.file_offset with
  | none => rw [h] at run; simp at run
  | some p =>
    intro sum
    rw [h] at run
    obtain ⟨_,hp,_⟩ := sum
    have top : image.val.length ≤ Std.Usize.max := image.property
    have wide : (UScalar.cast .U64 image.len).val = image.val.length := by
      rw [widen]; simp
    simp only at run
    split at run
    · simp at run
    rename_i low
    have low : ¬ (UScalar.cast .U64 image.len).val < p.val := low
    obtain ⟨r,sub,wsub,hr⟩ := Straight.minus64 (UScalar.cast .U64 image.len) p (by omega)
    simp only [sub,wsub,bind_ok] at run
    split at run
    · simp at run
    rename_i room
    have room : ¬ r.val < 8 := room
    have narrow : (UScalar.cast .Usize p).val = p.val := narrow p (by omega)
    obtain ⟨n,a,back,add,wadd,cut,copy,made⟩ := MachoStore.store image (UScalar.cast .Usize p) w (by omega)
    simp only [add,wadd,cut,copy,bind_ok,uncurry_apply_pair,ok.injEq,Prod.mk.injEq,true_and] at run
    rw [run] at made
    refine ⟨?_,by omega,?_⟩
    · have := congrArg ByteArray.size made
      simpa using this
    · rw [made,narrow,hp,hd]

#print axioms strides
#print axioms store

end bald_macho_chained.MachoChainedSteps
