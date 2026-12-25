import PatchedLink

/-! What a patch must leave when it moves or adds sections: the file that a full link writes at the new places.

`PatchedLink` describes a file by its pieces. Here each piece comes from a `Source`: the bytes of an input or the row of
a table, with the names that it reads. What it holds depends only on where these names and the piece itself are. So a
patch has to write the pieces that it moves or adds, and those that read a name that moved. The rest stays.

The new layout is Bald's own choice. It has a section for each segment that the patch added, and a jump where a moved
function was. The claim is that the file is right for this layout, not that a link from scratch would choose it.

Nothing here depends on the kind of output, on the mode or on the target. -/
namespace ReplacedLink
open PatchedLink (Image Piece Written Stamp stamped)
variable {ν β : Type}

/-- The address of each name. A function that moved has two: its symbol can stay at the jump to its code. -/
abbrev Places (ν : Type) := ν → Nat

/-- What a link copies to one place, with the names that it reads: a section, an unwind record, a jump, a slot, or a
row of the symbol table, of a relocation table, of the search table for unwinding or of the headers. -/
structure Source (ν β : Type) where
  bytes : List β
  reads : List ν
  /-- What the link stores in byte `k`, given the places and its own address, if it is not the input's byte. -/
  field : Places ν → Nat → Nat → Option β
  only : ∀ {p q : Places ν} (at_ : Nat), (∀ n ∈ reads, p n = q n) → field p at_ = field q at_
  align : Nat
  /-- It is loaded, and the program writes or runs it. -/
  loaded : Bool
  written : Bool
  runs : Bool

/-- A source at its place: `size` bytes of memory from `address`, and the file from `start` up to `stop`. Data that is
all zero can have no bytes in the file. -/
structure Placed (ν β : Type) where
  source : Source ν β
  address : Nat
  size : Nat
  start : Nat
  stop : Nat

/-- A LOAD segment. -/
structure Segment where
  address : Nat
  memory : Nat
  offset : Nat
  file : Nat
  written : Bool
  runs : Bool

/-- What a link chose: the segments, the address of each name, what is where, and the bytes between. -/
structure Layout (ν β : Type) where
  segments : List Segment
  names : Places ν
  placed : List (Placed ν β)
  rest : Image β
  fill : Nat → Nat → Nat → β
  zero : β
  stamp : Option (Stamp β)

def Placed.piece (names : Places ν) (p : Placed ν β) : Piece β :=
  ⟨p.start,p.source.bytes,p.stop,p.source.field names p.address⟩

/-- Byte `j` of the file is in the room of the piece. -/
def Placed.Has (p : Placed ν β) (j : Nat) : Prop := p.start ≤ j ∧ j < p.stop
instance (p : Placed ν β) (j : Nat) : Decidable (p.Has j) := inferInstanceAs (Decidable (_ ∧ _))

/-- **What is assumed of a full link**: at any layout it writes each source at its place, with the addresses of the names
that the source reads. -/
def Layout.written (l : Layout ν β) : Written β :=
  ⟨l.placed.map (Placed.piece l.names),l.rest,l.fill,l.zero,l.stamp⟩

/-- Two pieces share no byte, in the file or in memory. -/
def Clear (p q : Placed ν β) : Prop := (p.stop ≤ q.start ∨ q.stop ≤ p.start) ∧
  (p.source.loaded → q.source.loaded → p.address + p.size ≤ q.address ∨ q.address + q.size ≤ p.address)

/-- The place suits what is there. -/
structure Suits (segments : List Segment) (p : Placed ν β) : Prop where
  aligned : p.source.align ∣ p.address
  mapped : p.source.loaded → ∃ s ∈ segments, s.address ≤ p.address ∧ p.address + p.size ≤ s.address + s.memory ∧
    (p.start < p.stop → p.start + s.address = p.address + s.offset ∧ p.stop ≤ s.offset + s.file) ∧
    (p.source.written → s.written) ∧ (p.source.runs → s.runs)

/-- A layout in which every piece has room of its own at a suitable place, and the build ID too. -/
structure Sound (l : Layout ν β) : Prop where
  apart : l.placed.Pairwise Clear
  stamp : ∀ s ∈ l.stamp, ∀ p ∈ l.placed, p.stop ≤ s.start ∨ s.stop ≤ p.start
  suits : ∀ p ∈ l.placed, Suits l.segments p

/-- How the new layout comes from the old one. `gone` is what the old file had and the new one lacks or has elsewhere.
`fresh` is what the patch lays out: what it moves or adds, and what it writes again at its old place. -/
structure Moves (old new : Layout ν β) (kept gone fresh : List (Placed ν β)) : Prop where
  before : old.placed.Perm (kept ++ gone)
  after : new.placed.Perm (kept ++ fresh)
  segments : ∀ s ∈ old.segments, s ∈ new.segments
  same : new.fill = old.fill ∧ new.zero = old.zero ∧ new.stamp = old.stamp
  /-- Between the pieces a full link writes what it wrote before, except where a piece went away. -/
  rest : ∀ j, (∀ p ∈ gone, ¬p.Has j) → (∀ p ∈ fresh, ¬p.Has j) → new.rest j = old.rest j

/-- (1) Each new piece has free room at a suitable place: it shares no byte with what stays, with the build ID or with
another new piece. -/
structure Free (new : Layout ν β) (kept fresh : List (Placed ν β)) : Prop where
  stays : ∀ p ∈ kept, ∀ q ∈ fresh, Clear p q
  apart : fresh.Pairwise Clear
  stamp : ∀ s ∈ new.stamp, ∀ p ∈ fresh, p.stop ≤ s.start ∨ s.stop ≤ p.start
  suits : ∀ p ∈ fresh, Suits new.segments p

/-- (2) What stays reads no name that moved. So every piece and every row of a table that names one is written again. -/
def Follows (old new : Layout ν β) (kept : List (Placed ν β)) : Prop :=
  ∀ p ∈ kept, ∀ n ∈ p.source.reads, new.names n = old.names n

/-- What the patch did to the file. -/
structure Did (new : Layout ν β) (gone fresh : List (Placed ν β)) (before after : Image β) : Prop where
  /-- It wrote each new piece as a full link does. -/
  wrote : ∀ p ∈ fresh, ∀ j, p.Has j → after j = new.written.byte (p.piece new.names) j
  /-- Where a piece went and no other is, it left what a full link has between pieces. -/
  cleared : ∀ p ∈ gone, ∀ j, p.Has j → (∀ q ∈ new.placed, ¬q.Has j) → after j = new.rest j
  /-- It wrote nothing else but the build ID. -/
  nothing : ∀ j, (∀ p ∈ gone, ¬p.Has j) → (∀ p ∈ fresh, ¬p.Has j) → (∀ s ∈ new.stamp, ¬(s.start ≤ j ∧ j < s.stop)) →
    after j = before j

theorem Clear.symm {p q : Placed ν β} (h : Clear p q) : Clear q p := ⟨h.1.symm,fun a b => (h.2 b a).symm⟩

theorem Clear.has {p q : Placed ν β} (h : Clear p q) {j : Nat} (a : p.Has j) : ¬q.Has j := by
  have := h.1
  unfold Placed.Has at *; omega

/-- The new layout is sound if the old one was and the new pieces have free room. -/
theorem sound {old new : Layout ν β} {kept gone fresh : List (Placed ν β)} (moves : Moves old new kept gone fresh)
    (was : Sound old) (free : Free new kept fresh) : Sound new where
  apart := by
    refine (moves.after.pairwise_iff Clear.symm).mpr (List.pairwise_append.mpr ⟨?_,free.apart,free.stays⟩)
    exact (List.pairwise_append.mp ((moves.before.pairwise_iff Clear.symm).mp was.apart)).1
  stamp := by
    intro s hs p hp
    rcases List.mem_append.mp (moves.after.mem_iff.mp hp) with h | h
    · exact was.stamp s (moves.same.2.2 ▸ hs) p (moves.before.mem_iff.mpr (List.mem_append_left _ h))
    · exact free.stamp s hs p h
  suits := by
    intro p hp
    rcases List.mem_append.mp (moves.after.mem_iff.mp hp) with h | h
    · obtain ⟨a,b⟩ := was.suits p (moves.before.mem_iff.mpr (List.mem_append_left _ h))
      exact ⟨a,fun l => let ⟨s,m,r⟩ := b l; ⟨s,moves.segments s m,r⟩⟩
    · exact free.suits p h

theorem Sound.image {l : Layout ν β} (h : Sound l) : PatchedLink.Apart l.written where
  pieces := List.pairwise_map.mpr (h.apart.imp fun c => c.1)
  stamp := by
    intro s hs p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact h.stamp s hs q hq

/-- **The claim.** The old file is the one of a full link. The new pieces have free room, nothing that stays reads a name
that moved, and the patch wrote the new pieces, cleared what they left and wrote nothing else. Then the new layout is
sound, and the patched file, with its build ID, is the one that a full link writes there. -/
theorem replaced {old new : Layout ν β} {kept gone fresh : List (Placed ν β)} (moves : Moves old new kept gone fresh)
    (was : Sound old) (free : Free new kept fresh) (follows : Follows old new kept)
    {before after : Image β} (full : before = old.written.image) (did : Did new gone fresh before after) :
    Sound new ∧ stamped new.zero new.stamp after = new.written.image := by
  have now := sound moves was free
  refine ⟨now,PatchedLink.stamped_same (zero := new.zero) (s := new.stamp) fun j away => ?_⟩
  have old_mem {p} (h : p ∈ kept) : p ∈ old.placed := moves.before.mem_iff.mpr (List.mem_append_left _ h)
  have was_clear := List.pairwise_append.mp ((moves.before.pairwise_iff Clear.symm).mp was.apart)
  -- The plain byte of a piece, and the one between pieces.
  have inside {l : Layout ν β} (s : Sound l) (st : ∀ t ∈ l.stamp, ¬(t.start ≤ j ∧ j < t.stop)) {p : Placed ν β}
      (hp : p ∈ l.placed) (has : p.Has j) : l.written.plain j = l.written.byte (p.piece l.names) j := by
    rw [← PatchedLink.found s.image (List.mem_map_of_mem hp) has]
    show _ = stamped l.zero l.stamp l.written.plain j
    unfold stamped
    cases h : l.stamp with
    | none => rfl
    | some t => simp only [st t h,ite_false]
  have between {l : Layout ν β} (none_ : ∀ p ∈ l.placed, ¬p.Has j) : l.written.plain j = l.rest j := by
    have : l.written.pieces.find? (·.Has j) = none := by
      rw [List.find?_eq_none]
      intro q hq
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      have : ¬(p.piece l.names).Has j := none_ p hp
      simpa only [decide_eq_true_eq] using this
    simp only [Written.plain,this]; rfl
  have kept_byte (g : ∀ p ∈ gone, ¬p.Has j) (f : ∀ p ∈ fresh, ¬p.Has j) : after j = old.written.plain j := by
    rw [did.nothing j g f away,full]
    show stamped old.zero old.stamp old.written.plain j = _
    unfold stamped
    cases h : old.stamp with
    | none => rfl
    | some t => simp only [away t (moves.same.2.2 ▸ h),ite_false]
  by_cases some_ : ∃ p ∈ new.placed, p.Has j
  · obtain ⟨p,hp,has⟩ := some_
    rw [inside now away hp has]
    rcases List.mem_append.mp (moves.after.mem_iff.mp hp) with h | h
    · rw [kept_byte (fun q hq => (was_clear.2.2 p h q hq).has has) (fun q hq => (free.stays p h q hq).has has),
        inside was (moves.same.2.2 ▸ away) (old_mem h) has]
      unfold Written.byte Placed.piece Layout.written
      rw [moves.same.1,p.source.only p.address (follows p h)]
    · exact did.wrote p h j has
  · have none_ : ∀ p ∈ new.placed, ¬p.Has j := fun p hp has => some_ ⟨p,hp,has⟩
    rw [between none_]
    have f : ∀ p ∈ fresh, ¬p.Has j := fun p hp => none_ p (moves.after.mem_iff.mpr (List.mem_append_right _ hp))
    by_cases g : ∃ p ∈ gone, p.Has j
    · obtain ⟨p,hp,has⟩ := g
      exact did.cleared p hp j has none_
    · have g : ∀ p ∈ gone, ¬p.Has j := fun p hp has => g ⟨p,hp,has⟩
      rw [kept_byte g f,moves.rest j g f]
      refine between fun p hp => ?_
      rcases List.mem_append.mp (moves.before.mem_iff.mp hp) with h | h
      · exact none_ p (moves.after.mem_iff.mpr (List.mem_append_left _ h))
      · exact g p h

/-- `q` is an equal copy of `p` at the same place, as two objects can have of a COMDAT group: it has the same bytes,
its relocations store the same there, and it needs the same of its place. -/
structure Alike (names : Places ν) (p q : Placed ν β) : Prop where
  place : q.address = p.address ∧ q.size = p.size ∧ q.start = p.start ∧ q.stop = p.stop
  bytes : q.source.bytes = p.source.bytes
  stores : q.source.field names q.address = p.source.field names p.address
  needs : q.source.align = p.source.align ∧ q.source.loaded = p.source.loaded ∧ q.source.written = p.source.written ∧
    q.source.runs = p.source.runs

/-- The layout in which another link chose the copy `other p` instead of `p`. -/
def Layout.choose (l : Layout ν β) (other : Placed ν β → Placed ν β) : Layout ν β := { l with placed := l.placed.map other }

/-- **An equal copy is as good.** A full link that chooses other copies writes the same file, and its layout is as sound. So
`replaced` also holds for a patch that keeps a copy equal to the full link's. -/
theorem copied {l : Layout ν β} {other : Placed ν β → Placed ν β} (alike : ∀ p ∈ l.placed, Alike l.names p (other p)) :
    (l.choose other).written = l.written ∧ (Sound l → Sound (l.choose other)) := by
  have piece (p) (h : p ∈ l.placed) : (other p).piece l.names = p.piece l.names := by
    have a := alike p h
    have stores := a.stores
    rw [a.place.1] at stores
    simp only [Placed.piece,a.place,a.bytes,stores]
  refine ⟨?_,fun s => ⟨?_,?_,?_⟩⟩
  · simp only [Layout.written,Layout.choose,List.map_map]
    congr 1
    exact List.map_congr_left piece
  · refine List.pairwise_map.mpr (s.apart.imp_of_mem fun {p q} hp hq c => ?_)
    have a := alike p hp
    have b := alike q hq
    simpa only [Clear,a.place,a.needs,b.place,b.needs] using c
  · intro t ht q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have a := alike p hp
    simpa only [a.place] using s.stamp t ht p hp
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have a := alike p hp
    obtain ⟨one,two⟩ := s.suits p hp
    exact ⟨by simpa only [a.place,a.needs] using one,by simpa only [Layout.choose,a.place,a.needs] using two⟩

/-- What the program has in memory at an address, if the file has it. -/
def Layout.at (l : Layout ν β) (address : Nat) : Option β :=
  (l.segments.find? fun s => decide (s.address ≤ address ∧ address < s.address + s.file)).bind fun s =>
    l.written.image (address - s.address + s.offset)

/-- The `size` bytes at `a` and at `b` are the same, and the program can't write them. -/
def Constant (l : Layout ν β) (size a b : Nat) : Prop :=
  (∀ k < size, l.at (a + k) = l.at (b + k) ∧ l.at (a + k) ≠ none) ∧
    ∀ x ∈ [a, b], ∃ s ∈ l.segments, s.written = false ∧ s.address ≤ x ∧ x + size ≤ s.address + s.memory

/-- `q` is a copy as good as `p`, but where `q` reads the name `n`, `p` reads `twin n`. That is at the same address, or both
are constants of the same bytes: each object has its own copy of the text that an inline function uses. -/
structure Similar (l : Layout ν β) (twin : ν → ν) (size : ν → Nat) (p q : Placed ν β) : Prop where
  place : q.address = p.address ∧ q.size = p.size ∧ q.start = p.start ∧ q.stop = p.stop
  bytes : q.source.bytes = p.source.bytes
  stores : p.source.field l.names p.address = q.source.field (l.names ∘ twin) q.address
  needs : q.source.align = p.source.align ∧ q.source.loaded = p.source.loaded ∧ q.source.written = p.source.written ∧
    q.source.runs = p.source.runs
  leads : ∀ n ∈ q.source.reads, l.names (twin n) = l.names n ∨ Constant l (size n) (l.names (twin n)) (l.names n)

/-- **A copy that reads another copy of a constant.** The files with the one and with the other differ only in what the
relocations of such a copy store, and there both lead to the same bytes. The layout is as sound. -/
theorem similar {l : Layout ν β} {other : Placed ν β → Placed ν β} {twin : ν → ν} {size : ν → Nat}
    (like : ∀ p ∈ l.placed, Similar l twin size p (other p)) :
    (Sound l → Sound (l.choose other)) ∧
    ∀ j, (l.choose other).written.plain j = l.written.plain j ∨
      ∃ p ∈ l.placed, p.Has j ∧ (p.source.field l.names p.address (j - p.start) ≠ none ∨
          (other p).source.field l.names p.address (j - p.start) ≠ none) ∧
        ∃ n ∈ (other p).source.reads, Constant l (size n) (l.names (twin n)) (l.names n) := by
  refine ⟨fun s => ⟨?_,?_,?_⟩,fun j => ?_⟩
  · refine List.pairwise_map.mpr (s.apart.imp_of_mem fun {p q} hp hq c => ?_)
    have a := like p hp
    have b := like q hq
    simpa only [Clear,a.place,a.needs,b.place,b.needs] using c
  · intro t ht q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have a := like p hp
    simpa only [a.place] using s.stamp t ht p hp
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have a := like p hp
    obtain ⟨one,two⟩ := s.suits p hp
    exact ⟨by simpa only [a.place,a.needs] using one,by simpa only [Layout.choose,a.place,a.needs] using two⟩
  · -- The same piece has the byte in both files.
    have find (ps : List (Placed ν β)) (sub : ∀ p ∈ ps, p ∈ l.placed) :
        ((ps.map other).map (Placed.piece l.names)).find? (·.Has j) =
          (ps.find? fun p => decide (p.Has j)).map fun p => (other p).piece l.names := by
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        have a := like p (sub p (List.mem_cons_self ..))
        have has : ((other p).piece l.names).Has j ↔ p.Has j := by
          show (other p).start ≤ j ∧ j < (other p).stop ↔ _
          rw [a.place.2.2.1,a.place.2.2.2]; rfl
        by_cases h : p.Has j
        · rw [List.map_cons,List.map_cons,List.find?_cons_of_pos (by simpa using has.mpr h),List.find?_cons_of_pos (by simpa using h)]; rfl
        · rw [List.map_cons,List.map_cons,List.find?_cons_of_neg (by simpa using fun x => h (has.mp x)),List.find?_cons_of_neg (by simpa using h)]
          exact ih fun q hq => sub q (List.mem_cons_of_mem _ hq)
    have mine (ps : List (Placed ν β)) : (ps.map (Placed.piece l.names)).find? (·.Has j) =
        (ps.find? fun p => decide (p.Has j)).map (Placed.piece l.names) := by rw [List.find?_map]; rfl
    have left : (l.choose other).written.pieces.find? (·.Has j) = _ := find l.placed fun _ h => h
    have right : l.written.pieces.find? (·.Has j) = _ := mine l.placed
    unfold Written.plain
    rw [left,right]
    cases at_ : l.placed.find? fun p => decide (p.Has j) with
    | none => exact .inl rfl
    | some p =>
      have hp := List.mem_of_find?_eq_some at_
      have has : p.Has j := by simpa using List.find?_some at_
      have a := like p hp
      by_cases same : ∀ n ∈ (other p).source.reads, l.names (twin n) = l.names n
      · have stores := a.stores
        rw [(other p).source.only (p := l.names ∘ twin) (q := l.names) (other p).address same,a.place.1] at stores
        left
        simp only [Option.map_some,Written.byte,Placed.piece,a.place,a.bytes,← stores]; rfl
      · obtain ⟨n,hn⟩ := Classical.not_forall.mp same
        obtain ⟨hn,ne⟩ := Classical.not_imp.mp hn
        have twins := (a.leads n hn).resolve_left ne
        by_cases none_ : p.source.field l.names p.address (j - p.start) = none ∧
            (other p).source.field l.names p.address (j - p.start) = none
        · left
          simp only [Option.map_some,Written.byte,Placed.piece,a.place,a.bytes,none_]; rfl
        · right
          refine ⟨p,hp,has,?_,n,hn,twins⟩
          by_cases one : p.source.field l.names p.address (j - p.start) = none
          · exact .inr fun two => none_ ⟨one,two⟩
          · exact .inl one

end ReplacedLink

#print axioms ReplacedLink.replaced
#print axioms ReplacedLink.copied
#print axioms ReplacedLink.similar
