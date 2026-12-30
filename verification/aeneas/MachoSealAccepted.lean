import MachoSeal
import MachoLinkBaldSeal

/-! The kernel accepts a file that ends with the signature which Bald's `encode` returns. -/
open Aeneas Aeneas.Std Result bald_macho_sign
open MachoLink.Tables (Holds pageHashes)
open MachoBytes (raw)
open MachoSeal (digest encode_signs)
namespace MachoSealAccepted

/-- **The signature is right** for each byte in front of it, if `hashes` are those of the file's pages (`MachoPageHash`) and the other numbers
are what the file's own header says of `__TEXT` and of its kind. -/
theorem signature_accepted {ident : Slice Std.U8} {len : Std.Usize} {limit base size : Std.U64} {main : Bool} {hashes : Slice (Array Std.U8 32#usize)}
    {out : alloc.vec.Vec Std.U8} (run : encode ident len limit base size main hashes = ok (.Ok out)) (inside : limit.val ≤ len.val) {b : ByteArray}
    (there : Holds b limit.val (raw out.val)) (ends : limit.val+out.val.length = b.size) (place : limit.val%16 = 0)
    (hashed : (hashes.val.map digest).toArray = pageHashes b limit.val 4096) {h : MachoLink.Runtime.Header} {t : MachoLink.Segment}
    (text : h.segments.find? (·.region.name == "__TEXT") = some t) (exec : base.val = t.region.offset ∧ size.val = t.region.stored)
    (kind : main = (h.kind == MachoLink.Runtime.Header.kindExecute)) :
    ∃ d : MachoLink.Runtime.Directory, d.Valid b h ⟨limit.val,out.val.length⟩ := by
  have signs := encode_signs ident len limit base size main hashes inside
  split at signs
  · rename_i w wrote
    obtain ⟨o,again,same⟩ := signs
    rw [run] at again
    obtain rfl : out = o := by simpa using again
    rw [same] at there
    refine MachoLink.Runtime.signature_valid (blob := ⟨limit.val,out.val.length⟩) wrote there (by rw [← same]; simp) place ends rfl rfl hashed text exec ?_
    rw [← kind]
    cases main <;> rfl
  · obtain ⟨_,bad⟩ := signs
    rw [run] at bad
    simp at bad

#print axioms signature_accepted
end MachoSealAccepted
