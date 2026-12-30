import LinkBytes
import PeLinkEdited

/-! What a writer in Rust leaves alone, in the words of the claim ([PeLinkEdited](../PeLinkEdited.lean)). -/
open Aeneas Aeneas.Std
open LinkBytes (bytes)
open PeLink.Meaning (Edited)
namespace EditedBytes

theorem at_place (l : List Std.U8) (i : Nat) : (bytes l).data[i]? = l[i]?.map LinkBytes.raw := by
  unfold bytes
  simp

theorem edited {l m : List Std.U8} {edits : List (Nat × Nat)} (size : m.length = l.length) (others : ∀ i, (∀ e ∈ edits, i < e.1 ∨ e.1+e.2 ≤ i) → m[i]? = l[i]?) :
    Edited (bytes l) (bytes m) edits :=
  ⟨by rw [LinkBytes.bytes_size,LinkBytes.bytes_size,size],fun i free => by rw [at_place,at_place,others i free]⟩

#print axioms edited
end EditedBytes
