import DriverWriters
import DriverWritersPieces

/-! The Aeneas catalog builds HeaderStage with generated slice and byte types.
Keep those types as parameters here. The arguments to fromLeaves are
HeaderStage.leaves par grows settled ends returns, Left.same, HeaderStage.byte
and the representation of arbitrary starting buffers (HeaderClaims.slice_of).
Only the correspondence with the fixed driver trace is needed for Made.
The existence half alone would not say anything about that trace. -/
namespace DriverWriters
open LinkRoutes CoreLink

namespace Plan
variable {p : Plan}

/-- Take the frame condition from the universal half of HeaderStage.leaves.
The two arguments of Left are the underlying lists, not the slices. -/
theorem fromLeaves {S B : Type} {val : S → List B} {bytes : S → ByteArray} {toByte : B → UInt8}
    {Made : S → S → Prop} {Left : List B → List B → Prop} {header : Nat → Prop}
    {notes tables elf : Stores}
    (leaves : ∀ old, (val old).length = p.size →
      (∃ new, Made old new) ∧ ∀ new, Made old new → Left (val old) (val new))
    (same : ∀ {old new}, Left old new → ∀ i, ¬header i → ¬(p.image.finish ≤ i) → new[i]? = old[i]?)
    (byte : ∀ s (i : Nat), (bytes s).data[i]? = (val s)[i]?.map toByte)
    (slice : ∀ v, ∃ s, bytes s = fill p.size v ∧ (val s).length = p.size)
    (zone : ∀ i, header i → i < p.front ∨ p.Room .notes i)
    (run : ∀ old, (val old).length = p.size → ∃ new, Made old new ∧
      bytes new = write (write (write (bytes old) notes) tables) elf) :
    Preserves p.size (notes ++ tables ++ elf) p.metadata := by
  intro v i outside
  obtain ⟨old,init,len⟩ := slice v
  obtain ⟨new,made,out⟩ := run old len
  have left := (leaves old len).2 new made
  have unchanged := same left i (fun h => (zone i h).elim (fun f => outside (.inl f))
    (fun n => outside (.inr (.inl n)))) (fun t => outside (.inr (.inr t)))
  rw [← init,write_append,write_append,← out,byte,byte,unchanged]

/-- A piece can be empty or cover only part of its destination. -/
def Inside (lo hi : Nat) (ps : Pieces) : Prop := ∀ q ∈ ps, lo ≤ q.1 ∧ q.1 + q.2.size ≤ hi

theorem Inside.bounds {lo hi ps} (h : Inside lo hi ps) {x} (m : x ∈ stores ps) :
    lo ≤ x.1 ∧ x.1 < hi := by
  obtain ⟨q,mq,l,u⟩ := range m
  have := h q mq
  omega

/-- The piece model of the writers discharges all individual store bounds.
Only intervals of whole pieces and the frame conditions of the stages remain. -/
theorem ofPieces {jobs : Group → Pieces} (checked : p.Checked)
    (ran : ∀ g, ∃ b, Patch.puts (zeros p.size) (jobs g) = .ok b)
    (contents : Preserves p.size (stores (jobs .inputs)) p.input)
    (dynamic : Preserves p.size (stores (jobs .dynamic)) (p.Room .dynamic))
    (unwind : Preserves p.size (stores (jobs .frames)) (p.Room .frames))
    (leaves : Preserves p.size (stores (jobs .notes) ++ stores (jobs .tables) ++ stores (jobs .headers)) p.metadata)
    (notes : Inside p.front p.image.finish (jobs .notes))
    (symbols : Inside p.base p.size (jobs .tables))
    (elf : Inside 0 p.front (jobs .headers)) :
    p.Facts (fun g => stores (jobs g)) where
  checked := checked
  fits g x m := by
    obtain ⟨b,ok⟩ := ran g
    simpa only [zeros,ByteArray.size,Array.size_replicate] using (puts ok).2 x m
  contents := contents
  dynamic := dynamic
  unwind := unwind
  leaves := leaves
  notes _ m := notes.bounds m
  symbols _ m := (symbols.bounds m).1
  elf _ m := (elf.bounds m).2

#print axioms fromLeaves
#print axioms ofPieces
end Plan
end DriverWriters
