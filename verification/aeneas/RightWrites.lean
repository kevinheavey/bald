import AnyOrder
import ReplacedLink

/-! A patch does what it should (`ReplacedLink.Did`) if each byte that it writes is right, unless it writes that byte again later, and
the bytes that it doesn't write were right. So the proofs about `Did` can be about one write at a time. -/
open AnyOrder (W put Covers)
open ReplacedLink (Layout Placed Did)
open PatchedLink (Image)
namespace RightWrites
variable {ν β : Type}

/-- `b` is what byte `j` of the file must be: a byte of the new piece there, or what a full link has where only an old piece was, or
the old byte. -/
structure Right (new : Layout ν β) (gone fresh : List (Placed ν β)) (before : Image β) (j : Nat) (b : Option β) : Prop where
  piece : ∀ p ∈ fresh, p.Has j → b = new.written.byte (p.piece new.names) j
  between : (∃ p ∈ gone, p.Has j) → (∀ q ∈ new.placed, ¬q.Has j) → b = new.rest j
  other : (∀ p ∈ gone, ¬p.Has j) → (∀ p ∈ fresh, ¬p.Has j) → (∀ s ∈ new.stamp, ¬(s.start ≤ j ∧ j < s.stop)) → b = before j

theorem did {new : Layout ν β} {gone fresh : List (Placed ν β)} {file : List β} {ws : List (W β)}
    (fits : ∀ w ∈ ws, w.1 + w.2.length ≤ file.length)
    (written : ∀ earlier w later, ws = earlier ++ w :: later → ∀ j, Covers j w → (∀ v ∈ later, ¬Covers j v) →
      Right new gone fresh (file[·]?) j w.2[j - w.1]?)
    (untouched : ∀ j, (∀ w ∈ ws, ¬Covers j w) → Right new gone fresh (file[·]?) j file[j]?) :
    Did new gone fresh (file[·]?) ((ws.foldl put file)[·]?) := by
  have right (j : Nat) : Right new gone fresh (file[·]?) j (ws.foldl put file)[j]? := by
    rw [AnyOrder.byte fits j]
    cases last : ws.reverse.find? (Covers j ·) with
    | none => exact untouched j fun w m => by simpa using List.find?_eq_none.mp last w (List.mem_reverse.mpr m)
    | some w =>
      obtain ⟨hit,later,earlier,split,miss⟩ := List.find?_eq_some_iff_append.mp last
      refine written earlier.reverse w later.reverse ?_ j (by simpa using hit) fun v m => by simpa using miss v (List.mem_reverse.mp m)
      have := congrArg List.reverse split
      simpa using this
  exact ⟨fun p m j has => (right j).piece p m has,fun p m j has none_ => (right j).between ⟨p,m,has⟩ none_,
    fun j a b c => (right j).other a b c⟩

#print axioms did

end RightWrites
