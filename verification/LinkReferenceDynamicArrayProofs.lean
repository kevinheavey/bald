import LinkReferenceDynamicRelrProofs
import LinkReferenceDynamic
import DynTlsElf
import DynSearch
import LinkReferenceDynamicPackProofs
import DynLifecycle

/-! From priority order through the physical dynamic tags to callback
words after relocation. Finalization walks the same array backwards. -/
namespace LinkReference.Dynamic.Callbacks
open Relr.Dynamic Relr.Elf LinkObjects

variable {b : ByteArray} {o : Dso} {m : Map} {extra : List (Option Request)} {k : LinkArrays.Family} {p : Piece}

theorem ordered {files : List Batch.ObjectFile} {ps : List Part} {g : Batch.Group}
    (ok : Batch.pack files (prioritize ps) (label k) = .ok g) :
    let parts := g.slots.map Packing.Piece.part
    parts.Pairwise (fun a b => LinkArrays.order a.name ≤ LinkArrays.order b.name) ∧
    ∀ a b, [a,b].Sublist ps → Batch.family a = label k → Batch.family b = label k →
      LinkArrays.order a.name = LinkArrays.order b.name → [a,b].Sublist parts := by
  have trans (a b c : Part) : byPriority a b → byPriority b c → byPriority a c := by
    simp [byPriority]
    omega
  have total (a b : Part) : byPriority a b || byPriority b a := by
    simp [byPriority]
    omega
  intro parts
  unfold parts
  rw [(Batch.packed ok).1]
  constructor
  · simpa [prioritize,byPriority] using
      (List.pairwise_mergeSort trans total ps).filter (fun a => Batch.family a == label k)
  intro a b pair left right eq
  have kept := List.pair_sublist_mergeSort trans total
    (show byPriority a b by simp [byPriority,eq]) pair
  simpa [left,right,prioritize] using kept.filter (fun a => Batch.family a == label k)

end LinkReference.Dynamic.Callbacks
