/-! What a patch must leave: the file that a full link of the new inputs writes.

`Written` describes what a full link writes. It copies pieces of its inputs to the places that its
layout chose, relocations write some bytes of these pieces, and `rest` is everything else: headers,
tables, joined strings and gaps. Nothing here depends on the kind of output or on the target.

The comparison is with a full link at the old layout. A link that starts afresh may choose another one.

An edit that keeps the layout changes only the pieces (`Keeps`). For each piece, a patch leaves the old
bytes (`Untouched`), copies the new ones around the relocations (`Restored`), or copies them and moves the
values that relocations left (`Resized`). `patched` says that the file is then the one of a full link.

Moved or added pieces and changed definitions need another `Keeps`, not another `Written`. `mended`, on
which `patched` rests, compares the files byte by byte and serves them too. -/
namespace PatchedLink
variable {β : Type}

/-- The byte at each place of a file, and nothing past its end. -/
abbrev Image (β : Type) := Nat → Option β

/-- Bytes that a full link copies from an input to one place: a section, an unwind record or the size of a symbol. -/
structure Piece (β : Type) where
  start : Nat
  bytes : List β
  /-- The end of the room that the layout gave it. -/
  stop : Nat
  /-- What relocations leave in byte `k` of the piece, if they write that byte. -/
  field : Nat → Option β

def Piece.Has (p : Piece β) (j : Nat) : Prop := p.start ≤ j ∧ j < p.stop
instance (p : Piece β) (j : Nat) : Decidable (p.Has j) := inferInstanceAs (Decidable (_ ∧ _))

/-- The build ID, if it is a hash of the file. -/
structure Stamp (β : Type) where
  start : Nat
  stop : Nat
  digest : Image β → Nat → β

/-- What a full link writes. -/
structure Written (β : Type) where
  pieces : List (Piece β)
  /-- The bytes outside of the pieces. -/
  rest : Image β
  /-- Byte `j` of the filling between two places. No-ops depend on where they start. -/
  fill : Nat → Nat → Nat → β
  zero : β
  stamp : Option (Stamp β)

/-- A byte of a piece in the file: what a relocation left, else the input's, and the filling behind. -/
def Written.byte (w : Written β) (p : Piece β) (j : Nat) : Option β :=
  if j < p.start + p.bytes.length then (p.field (j - p.start)).or p.bytes[j - p.start]?
  else some (w.fill (p.start + p.bytes.length) p.stop j)

/-- The file before it has a build ID. -/
def Written.plain (w : Written β) : Image β := fun j =>
  match w.pieces.find? (·.Has j) with
  | some p => w.byte p j
  | none => w.rest j

/-- The build ID is the hash of the file with zeros in its place. -/
def stamped (zero : β) (s : Option (Stamp β)) (m : Image β) : Image β :=
  match s with
  | none => m
  | some s => fun j => if s.start ≤ j ∧ j < s.stop then
      some (s.digest (fun i => if s.start ≤ i ∧ i < s.stop then some zero else m i) j) else m j

/-- The file that a full link leaves. -/
def Written.image (w : Written β) : Image β := stamped w.zero w.stamp w.plain

/-- No byte belongs to two pieces, and the build ID to none. -/
structure Apart (w : Written β) : Prop where
  pieces : w.pieces.Pairwise fun p q => p.stop ≤ q.start ∨ q.stop ≤ p.start
  stamp : ∀ s ∈ w.stamp, ∀ p ∈ w.pieces, p.stop ≤ s.start ∨ s.stop ≤ p.start

/-- **What is assumed of a full link** whose inputs were edited and whose layout is the old one: each piece
has its old room, and nothing changes outside of the pieces. `pairs` has each piece before and after the edit. -/
structure Keeps (old new : Written β) (pairs : List (Piece β × Piece β)) : Prop where
  before : old.pieces = pairs.map (·.1)
  after : new = { old with pieces := pairs.map (·.2) }
  rooms : ∀ x ∈ pairs, x.2.start = x.1.start ∧ x.2.stop = x.1.stop

theorem stamped_same {zero : β} {s : Option (Stamp β)} {m n : Image β}
    (same : ∀ j, (∀ t ∈ s, ¬(t.start ≤ j ∧ j < t.stop)) → m j = n j) : stamped zero s m = stamped zero s n := by
  cases s with
  | none => funext j; exact same j (by simp)
  | some t =>
    have blank : (fun i => if t.start ≤ i ∧ i < t.stop then some zero else m i) =
        fun i => if t.start ≤ i ∧ i < t.stop then some zero else n i := by
      funext i
      by_cases h : t.start ≤ i ∧ i < t.stop
      · simp [h]
      · simp only [h,ite_false]; exact same i (by simpa using h)
    funext j
    unfold stamped
    by_cases h : t.start ≤ j ∧ j < t.stop
    · simp only [h,and_self,ite_true,blank]
    · simp only [h,ite_false]; exact same j (by simpa using h)

/-- The byte of a piece in the file before it has a build ID. -/
theorem found {w : Written β} (apart : Apart w) {p : Piece β} (mem : p ∈ w.pieces) {j : Nat} (has : p.Has j) :
    w.image j = w.byte p j := by
  have find : w.pieces.find? (·.Has j) = some p := by
    have single := apart.pieces
    generalize w.pieces = l at mem single
    clear apart
    induction single with
    | nil => cases mem
    | @cons a l far _ ih =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.find?_cons_of_pos (by simpa using has)
      · rw [List.find?_cons_of_neg]
        · exact ih mem
        · have := far p mem
          have : ¬a.Has j := by unfold Piece.Has at *; omega
          simpa using this
  have free := apart.stamp
  unfold Written.image stamped
  cases s : w.stamp with
  | none => simp only [Written.plain,find]
  | some t =>
    have := free t s p mem
    unfold Piece.Has at has
    simp only [show ¬(t.start ≤ j ∧ j < t.stop) by omega,ite_false,Written.plain,find]

/-- A file with the new bytes in every piece and the old ones outside of them is the new file. -/
theorem mended {old new : Written β} {pairs : List (Piece β × Piece β)} (keeps : Keeps old new pairs) {m : Image β}
    (outside : ∀ j, (∀ p ∈ new.pieces, ¬p.Has j) → (∀ s ∈ new.stamp, ¬(s.start ≤ j ∧ j < s.stop)) → m j = old.image j)
    (inside : ∀ p ∈ new.pieces, ∀ j, p.Has j → m j = new.byte p j) : stamped new.zero new.stamp m = new.image := by
  have stamp : new.stamp = old.stamp := by rw [keeps.after]
  have rest : new.rest = old.rest := by rw [keeps.after]
  have pieces : new.pieces = pairs.map (·.2) := by rw [keeps.after]
  refine stamped_same fun j free => ?_
  unfold Written.plain
  cases h : new.pieces.find? (·.Has j) with
  | some p => exact inside p (List.mem_of_find?_eq_some h) j (by simpa using List.find?_some h)
  | none =>
    have none_ : ∀ p ∈ new.pieces, ¬p.Has j := by simpa using h
    have gone : old.pieces.find? (·.Has j) = none := by
      rw [List.find?_eq_none,keeps.before]
      intro p listed
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp listed
      have := none_ x.2 (pieces ▸ List.mem_map_of_mem mem)
      obtain ⟨a,b⟩ := keeps.rooms x mem
      have : ¬x.1.Has j := by unfold Piece.Has at *; omega
      simpa using this
    rw [outside j none_ free]
    unfold Written.image stamped
    cases s : old.stamp with
    | none => simp only [Written.plain,gone,rest]
    | some t => simp only [free t (stamp ▸ s),ite_false,Written.plain,gone,rest]

/-! ## The three ways to bring a piece up to date

`before` is the old file, `after` the patched one. -/

/-- The piece has its old size. What relocations write, they write as before, and only inside `window`.
Where they leave a byte of the window alone, the input has its old one. -/
structure Steady (p q : Piece β) (window : Nat → Prop) : Prop where
  start : q.start = p.start
  size : q.bytes.length = p.bytes.length
  field : q.field = p.field
  covers : ∀ k, (q.field k).isSome → window k
  windows : ∀ k, window k → q.field k = none → q.bytes[k]? = p.bytes[k]?

/-- Bald compared the new bytes with the old file outside of the windows, and wrote nothing. -/
def Untouched (window : Nat → Prop) (q : Piece β) (before after : Image β) : Prop :=
  ∀ j, q.Has j → after j = before j ∧
    (j < q.start + q.bytes.length → ¬window (j - q.start) → before j = q.bytes[j - q.start]?)

/-- Bald copied the new bytes outside of the windows, and left the rest of the piece as it was. -/
def Restored (window : Nat → Prop) (q : Piece β) (before after : Image β) : Prop :=
  ∀ j, q.Has j → (j < q.start + q.bytes.length → ¬window (j - q.start) → after j = q.bytes[j - q.start]?) ∧
    (¬(j < q.start + q.bytes.length ∧ ¬window (j - q.start)) → after j = before j)

/-- The size may change. Bald copied the new bytes, filled the room behind them and wrote each value that a
relocation left at its new place, `moved` by the distance if it is relative to that place. -/
structure Resized (fill : Nat → Nat → Nat → β) (q : Piece β) (after : Image β) : Prop where
  fields : ∀ k v, k < q.bytes.length → q.field k = some v → after (q.start + k) = some v
  copied : ∀ k, k < q.bytes.length → q.field k = none → after (q.start + k) = q.bytes[k]?
  filled : ∀ j, q.start + q.bytes.length ≤ j → j < q.stop → after j = some (fill (q.start + q.bytes.length) q.stop j)

theorem Restored.exact {w v : Written β} {p q : Piece β} {window : Nat → Prop} {before after : Image β}
    (fills : v.fill = w.fill) (steady : Steady p q window) (stop : q.stop = p.stop)
    (old : ∀ j, p.Has j → before j = w.byte p j) (done : Restored window q before after) :
    ∀ j, q.Has j → after j = v.byte q j := by
  intro j has
  obtain ⟨new,kept⟩ := done j has
  have had : p.Has j := by unfold Piece.Has at *; rw [← steady.start,← stop]; exact has
  unfold Written.byte
  by_cases inside : j < q.start + q.bytes.length
  · rw [ite_eq_left inside]
    by_cases win : window (j - q.start)
    · rw [kept (by simp [win]),old j had]
      unfold Written.byte
      rw [ite_eq_left (by rw [← steady.start,← steady.size]; exact inside),← steady.start,← steady.field]
      cases f : q.field (j - q.start) with
      | none => rw [steady.windows _ win f]
      | some _ => rfl
    · rw [new inside win]
      cases f : q.field (j - q.start) with
      | none => rfl
      | some x => exact absurd (steady.covers _ (by rw [f]; rfl)) win
  · rw [ite_eq_right inside,kept (by simp [inside]),old j had]
    unfold Written.byte
    rw [ite_eq_right (by rw [← steady.start,← steady.size]; exact inside),← steady.start,← steady.size,stop,fills]

theorem Untouched.restored {window : Nat → Prop} {q : Piece β} {before after : Image β}
    (h : Untouched window q before after) : Restored window q before after :=
  fun j has => ⟨fun i w => (h j has).1.trans ((h j has).2 i w),fun _ => (h j has).1⟩

theorem Resized.exact {v : Written β} {q : Piece β} {after : Image β} (done : Resized v.fill q after) :
    ∀ j, q.Has j → after j = v.byte q j := by
  intro j ⟨lo,hi⟩
  unfold Written.byte
  by_cases inside : j < q.start + q.bytes.length
  · rw [ite_eq_left inside]
    obtain ⟨k,rfl⟩ : ∃ k, j = q.start + k := ⟨j - q.start,by omega⟩
    rw [Nat.add_sub_cancel_left]
    cases f : q.field k with
    | none => exact done.copied k (by omega) f
    | some x => exact done.fields k x (by omega) f
  · rw [ite_eq_right inside]; exact done.filled j (by omega) hi

/-- One piece after a patch. -/
inductive Mends (fill : Nat → Nat → Nat → β) (before after : Image β) (p q : Piece β) : Prop where
  | untouched (window) (steady : Steady p q window) (done : Untouched window q before after)
  | restored (window) (steady : Steady p q window) (done : Restored window q before after)
  | resized (done : Resized fill q after)

/-- A mended piece has the bytes that the new link writes there, if it had those of the old one. -/
theorem Mends.exact {w v : Written β} {p q : Piece β} {before after : Image β} (fills : v.fill = w.fill) (stop : q.stop = p.stop)
    (old : ∀ j, p.Has j → before j = w.byte p j) (mends : Mends v.fill before after p q) : ∀ j, q.Has j → after j = v.byte q j := by
  cases mends with
  | untouched w steady done => exact done.restored.exact fills steady stop old
  | restored w steady done => exact done.exact fills steady stop old
  | resized done => exact done.exact

/-- **The claim.** The old file is the one of a full link, and the patch mended every piece and wrote nothing
else. Then the patched file, with its build ID, is the one that a full link of the new inputs writes. -/
theorem patched {old new : Written β} {pairs : List (Piece β × Piece β)} (keeps : Keeps old new pairs) (apart : Apart old)
    {before after : Image β} (full : before = old.image) (mends : ∀ x ∈ pairs, Mends new.fill before after x.1 x.2)
    (nothing : ∀ j, (∀ p ∈ new.pieces, ¬p.Has j) → (∀ s ∈ new.stamp, ¬(s.start ≤ j ∧ j < s.stop)) → after j = before j) :
    stamped new.zero new.stamp after = new.image := by
  have fills : new.fill = old.fill := by rw [keeps.after]
  have pieces : new.pieces = pairs.map (·.2) := by rw [keeps.after]
  refine mended keeps (fun j a b => (nothing j a b).trans (congrFun full j)) ?_
  intro q listed
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp (pieces ▸ listed)
  have was : ∀ j, x.1.Has j → before j = old.byte x.1 j := fun j has => by
    rw [full]; exact found apart (keeps.before ▸ List.mem_map_of_mem mem) has
  exact (mends x mem).exact fills (keeps.rooms x mem).2 was

end PatchedLink

#print axioms PatchedLink.patched
