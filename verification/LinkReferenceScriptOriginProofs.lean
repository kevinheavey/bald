import LinkReferenceScriptOrigins
import LinkReferenceSequenceProofs

namespace LinkReference.ScriptOrigins
open LinkObjects Relr.Elf LinkResolve Relr.Dynamic

/-- The byte string and file origin for each extraction are fetched at
the same physical slot, even when several objects have identical data. -/
theorem pick_exact {base : Nat} {labels : List Script.Origin} {files : List ByteArray}
    {picked : List Object} {more : Named} (ok : pick base labels files picked = .ok more) :
    more.length = picked.length ∧
    ∀ (i : Nat) b path, more[i]? = some (b,path) →
      ∃ (o : Object) (k : Nat), picked[i]? = some o ∧ o.fileSlot = some (base+k) ∧
        files[k]? = some b ∧ labels[k]? = some path := by
  obtain ⟨_,_,copied⟩ := bind_read ok
  clear ok
  induction picked generalizing more with
  | nil =>
    cases copied
    simp
  | cons o os ih =>
    rw [List.mapM_cons] at copied
    obtain ⟨⟨b,path⟩,found,copied⟩ := bind_read copied
    obtain ⟨xs,rest,done⟩ := bind_read copied
    cases done
    obtain ⟨len,tail⟩ := ih rest
    refine ⟨by simp [len],?_⟩
    intro i data name atSlot
    cases i with
    | zero =>
      simp at atSlot
      obtain ⟨rfl,rfl⟩ := atSlot
      obtain ⟨k,slot,pos⟩ := Sequence.member_exact.mp found
      rw [List.getElem?_zip_eq_some] at pos
      exact ⟨o,k,rfl,slot,pos⟩
    | succ i => exact tail i data name atSlot

end LinkReference.ScriptOrigins
