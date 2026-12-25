import ClaimStages

/-! What the stage that writes contents owes: sections with their fields, words of the GOT, and PLT code. The places come from the layout and
the keys from the scan. `Filled` says that each slot holds what its key asks for. It is about every slot that Bald makes, also those that no kept
code uses, and is computed. [The test](contents_stage.py) runs it on files of Bald. -/
namespace SystemLink.Stages
open Std Meaning

/-- Where the slots are in memory. -/
structure Spots where
  /-- The first word of each entry of the GOT. -/
  words : List ((Slot × Key) × Nat) := []
  /-- PLT entries. -/
  calls : List (Key × Nat) := []
  /-- The dynamic symbols that a relocation can name. The stage for the dynamic tables makes these rows. -/
  rows : List (Key × Nat) := []
  deriving Inhabited

namespace Spots
variable (c : Case)

/-- The word at `a` holds what the slot is for, once the file is loaded. -/
def holds (t : Slot) (k : Key) (a : Nat) : Bool := match t with
  | .address => c.points a k 0
  | .threadOffset => c.initial a k 0
  | .general => c.general a k
  | .module => c.self a && c.view.word c.bytes (a+8) == some (.fixed 0)
  | .descriptor => (c.view.sites[a]?).any fun e => c.view.machine.request e.code == some .descriptor &&
      if e.row != 0 then e.addend == 0 && c.finds k e.row else c.label k == Case.moduleBase || c.owns k ((c.block.1 : Int)+e.addend) 0

/-- Each slot does what it is for. -/
def Filled (s : Spots) : Prop := (∀ x ∈ s.words, holds c x.1.1 x.1.2 x.2 = true) ∧ ∀ x ∈ s.calls, c.calls x.2 x.1 false = true

/-- The loader's relocations name no other symbols. -/
def Named (s : Spots) : Prop := ∀ e ∈ c.view.entries, e.row = 0 ∨ ∃ k, (k,e.row) ∈ s.rows ∧ c.finds k e.row = true

end Spots

/-- Two files have the same bytes in a zone. -/
def Same (zone : Nat → Prop) (a b : ByteArray) : Prop := a.size = b.size ∧ ∀ i, zone i → a.data[i]? = b.data[i]?

/-- What stream 126 proves about `apply`, which gets the program, the kept sections, the places and the slots with their keys, and changes only its `zone`
of the file. `Rest` is what the other writers put into the rest of the file, the headers and the dynamic section. The claim is about each file with the
bytes of this stage in it, so it does not depend on the order of the writers. -/
structure ContentsClaim (zone : Selection → Places → Nat → Prop) (Before : Selection → (Section → Bool) → Places → Spots → Prop)
    (Rest : Selection → Places → ByteArray → Prop) (apply : Selection → (Section → Bool) → Places → Spots → ByteArray → Option ByteArray) : Prop where
  touches : ∀ p kept w s old new, Before p kept w s → apply p kept w s old = some new → Same (fun i => ¬zone p w i) old new
  filled : ∀ p kept w s old new (f : File), Before p kept w s → apply p kept w s old = some new →
    Same (zone p w) new f.bytes → Rest p w f.bytes → File.open f.bytes w.startup = .ok f → s.Filled ⟨p,w,f⟩
  named : ∀ p kept w s old new (f : File), Before p kept w s → apply p kept w s old = some new →
    Same (zone p w) new f.bytes → Rest p w f.bytes → File.open f.bytes w.startup = .ok f → s.Named ⟨p,w,f⟩
  delivers : ∀ p kept w s old new (f : File), Before p kept w s → apply p kept w s old = some new →
    Same (zone p w) new f.bytes → Rest p w f.bytes → File.open f.bytes w.startup = .ok f →
      LinkReference.Equivalence.Delivers .contents ⟨p,w,f⟩
  /-- The file has room for what the stage writes, and fits into the address space. -/
  complete : ∀ p kept w s old, Before p kept w s → (∀ i, zone p w i → i < old.size) → old.size < 2^64 → (apply p kept w s old).isSome ∨ LinkReference.Equivalence.Excused p

end SystemLink.Stages
