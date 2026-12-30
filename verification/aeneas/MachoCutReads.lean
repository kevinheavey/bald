import MachoCutSplit
import MachoLinkWalkedReads

/-! What the walk of `-dead_strip` takes as given of an object (`Parts.Reads`), of Bald's reader and `split_object`. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input ParseRun
open MachoInput (held)
open MachoLink.Bald (Parts CutFrom Merged Refers Firm large)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]

/-- **An object that Bald reads and cuts is what the walk takes it for**, also after `__objc_imageinfo` has moved. The conditions are about unusual objects: zeros
of more than 2 GiB that the Lean linker can't divide, aliases that other files can't see, and records that lead to an empty piece. -/
theorem read_walk_ok (pods : MachoInput.Pods σ) {nm : Str} {d : Slice Std.U8} {o o' : MachoObject} {path : String} {f : MachoLink.ObjectFile} (read_ : parse_bytes_impl (σ := σ) nm d = ok (.Ok o))
    (lean : MachoLink.ObjectFile.parse path (LinkBytes.bytes d.val) = .ok f) (well : f.WellFormed) {atoms} (divided : f.divide = .ok atoms) {lsda : Bool} {narrow} (h : split_object lsda o narrow = ok o')
    (small : ∀ s ∈ (held o).sections, ¬(large s ∧ (held o).atoms = false)) (aliases : ∀ s ∈ f.symbols, ∀ t, s.location = .alias t → s.external = true) :
    ∃ x : Parts, x.held = held o' ∧ x.home = o'.sym_sect.val.map (UScalar.val ·) ∧ ∀ q, Merged x q →
      (∀ n m, Refers q (fun _ _ => False) n (.inl m) → ∀ (k : Nat) ps, q.pieces[k]? = some ps → ∀ a b, (a, b, m) ∈ ps → Firm ps (a, b, m)) → q.Reads f := by
  obtain ⟨x, e, home, cut_, _⟩ := read_split_ok pods read_ lean well divided h
  refine ⟨x, e, home, fun q merged firm => MachoLink.Bald.reads_of (MachoInput.parse_ok pods read_ lean) well (cut_.mono fun k c _ at_ atoms' ok => ?_) merged aliases firm⟩
  cases divided.symm.trans ok
  obtain ⟨s, hs, where_⟩ := at_
  refine ⟨s, hs, ?_⟩
  rcases where_ with a | a | a
  · exact .inl a
  · exact absurd a (small s (List.mem_of_getElem? hs))
  · exact .inr a

#print axioms read_walk_ok
end MachoCut
