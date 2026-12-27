import PatchField

/-! PC32 at a fixed place. Model the successful Relative32 branch of
bald-elf-incr-endbr-scalar/src/numeric.rs and the zero-or-one store in
BoundTarget::repair. This is an arithmetic bridge, independent of extraction. -/
namespace PatchField
open LinkPatch LinkLayout Relr Relr.Store Relr.Elf

/-- Keep both address-plus-addend sums wide. In particular a delta of
2^32 cannot disappear before the signed displacement check. -/
def relative (old : ByteArray) (a b : Field) : Option (List Copy) :=
  let stored := value (read (bytes old) a.file 4)
  let signed : Int := if stored < 2^31 then stored else (stored : Int) - 2^32
  let delta := ((b.target : Int) + b.addend) - ((a.target : Int) + a.addend)
  let next := signed + delta
  if -2^31 ≤ next ∧ next < 2^31 then
    let word := (next % 2^32).toNat
    some (if word = stored then [] else [⟨a.file,octets 4 word,[]⟩])
  else none

/-- The admitted PC-relative adjustment supplies the field check, including
the no-store case, without comparing the patched file to a fresh one. -/
theorem relative_checked {old : ByteArray} {a b : Field} {ops : List Copy}
    (ka : a.kind = .pc32 ∨ a.kind = .plt32) (kb : b.kind = .pc32 ∨ b.kind = .plt32)
    (file : a.file = b.file) (place : a.place = b.place)
    (was : Holds (bytes old) a) (fits : b.fits old.size)
    (made : relative old a b = some ops) : check old ops [b] := by
  have aw : a.width = 4 := by rcases ka with h|h <;> rw [Field.width,h] <;> rfl
  have bw : b.width = 4 := by rcases kb with h|h <;> rw [Field.width,h] <;> rfl
  have ab : a.base = a.place := by rcases ka with h|h <;> rw [Field.base,h]
  have bb : b.base = b.place := by rcases kb with h|h <;> rw [Field.base,h]
  let bits := a.kind.form.bits a.expression
  have stored : value (read (bytes old) a.file 4) = bits := by
    rw [← aw,was]
    exact octetsValue _ _ (Form.bits_fit _ _)
  have width : a.kind.form.width = 4 := aw
  have width' : b.kind.form.width = 4 := bw
  have word (x : Int) (h : x = bits ∨ x = (bits : Int) - 2^32) :
      ((x + (((b.target : Int) + b.addend) - ((a.target : Int) + a.addend))) % 2^32).toNat =
        b.kind.form.bits b.expression := by
    simp only [bits,Form.bits,width,width',Field.expression,ab,bb,place] at h ⊢
    omega
  unfold relative at made
  rw [stored] at made
  dsimp only at made
  generalize hs : (if bits < 2^31 then (bits : Int) else (bits : Int) - 2^32) = x at made
  split at made
  · rw [word x (by rw [← hs]; split <;> simp)] at made
    injection made with eq
    rw [← eq,check,Bool.and_eq_true,Bool.and_eq_true,checkFields_iff]
    refine ⟨⟨⟨by simpa using fits,List.pairwise_singleton ..⟩,?_⟩,?_⟩
    · split <;> simp [match_iff,write,file,Field.write,FileHistory.word,order,bw]
    · split
      · rename_i same
        have held : Holds (bytes old) b := by
          unfold Holds
          rw [← file,bw,← aw,was]
          simp only [Field.write,FileHistory.word,order,aw,bw,same,bits]
        simp [held]
      · simp [match_iff,write,file,Field.write,FileHistory.word,order,bw]
  · contradiction

end PatchField
