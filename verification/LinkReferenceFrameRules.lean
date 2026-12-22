import LinkReferenceFrameStream
import LinkReferenceCfaProofs

/-! Shared by ET_EXEC and ET_DYN comparisons. Read the selected rule
from the loaded record, using the actual FDE length and address. -/
namespace LinkReference.Frames.Stream
open LinkObjects.Unwind

variable {b : ByteArray} {t : Tables} {wanted : List Live} {f : Live}

theorem Correct.hit (ok : Correct b wanted t) (live : f ∈ wanted) {i : Nat}
    (inside : i < f.span.size) :
    ∃ r, search t.index (f.span.start+i) = some r ∧
      r.span = f.span ∧ Matches b f.instructions r := by
  obtain ⟨r,row,span,bytes⟩ := ok.2 _ live
  refine ⟨r,(ok.1.index_exact ..).mpr ⟨row,?_⟩,span,bytes⟩
  rw [span]
  unfold Contains
  omega

theorem Correct.rule (ok : Correct b wanted t) (live : f ∈ wanted) {i : Nat}
    (inside : i < f.span.size) :
    rules b t.index (f.span.start+i) =
      (Cfa.program f.instructions).bind (fun ops => Cfa.lookup ops f.span.size i) := by
  obtain ⟨r,hit,span,h,m⟩ := ok.hit live inside
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
  have equal : Cfa.program p = Cfa.program f.instructions := by
    rcases m p hp with rfl | ⟨_,_,same⟩
    · rfl
    exact same
  simp [rules,hit,hp,equal,span]

end LinkReference.Frames.Stream
