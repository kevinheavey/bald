import PeLinkMerging
import PeLinkView

/-! The rows of an export table as a linker plans them. Proofs about Bald's planner end in them, and `exported_rows` of PeLinkExported starts from
them. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

/-- One export that a linker plans. -/
structure Row where
  name : String
  /-- The DLL exports only the number. -/
  nameless : Bool
  ordinal : Nat
  /-- A name in another DLL, or a symbol. -/
  target : String ⊕ String
  deriving DecidableEq, Repr

/-- What the loader finds for a row, if `place` gives the addresses of symbols. -/
def Row.shown (place : String → Nat) (r : Row) : Export :=
  ⟨r.ordinal,if r.nameless then [] else [r.name],match r.target with
    | .inl t => .forward t
    | .inr s => .address (place s)⟩

/-- A row is what `w` wishes. -/
structure Row.Grants (r : Row) (w : Wish) : Prop where
  name : r.name = w.name
  nameless : r.nameless = w.nameless
  ordinal : w.ordinal.all (· == r.ordinal) = true
  target : r.target = if w.forward then .inl w.target else .inr w.target

end PeLink.Meaning
