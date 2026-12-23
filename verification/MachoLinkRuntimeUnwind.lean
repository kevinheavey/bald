import MachoLinkRuntimeFrames

/-! What the unwinder finds for a code address, from both tables, and a
check that every row of the result is what it finds. -/
namespace MachoLink.Runtime
open CoreLink
open Relr.Elf hiding need

structure Tables where
  compact : Option Compact.Index
  frames : List Frames.Record
  /-- The compact mode that defers to `__eh_frame`. -/
  dwarf : Nat
  deriving Inhabited

def mode (encoding : Nat) : Nat := encoding/2^24%16

/-- The search in `UnwindCursor::setInfoBasedOnIPRegister`. A compact row
can defer to a frame, and an address without a compact row needs one. A
row that defers to a missing frame leaves the unwinder stuck. -/
def Tables.find (t : Tables) (pc : Nat) : Option Found :=
  match t.compact.bind (·.lookup pc) with
  | some f =>
    if mode f.encoding = t.dwarf then
      (Frames.lookup t.frames (f.encoding%2^24) pc).map fun g => ⟨g.start,f.encoding,g.personality,g.lsda,some g.program⟩
    else some f
  | none => (Frames.scan t.frames pc).map fun g => ⟨g.start,t.dwarf*2^24,g.personality,g.lsda,some g.program⟩

def Tables.read (b : ByteArray) (h : Header) : Result Tables := do
  let compact ← match ← h.section? "__TEXT" "__unwind_info" with
    | some s => some <$> do Compact.read b (← Table.read b s) h.base
    | none => pure none
  let frames ← match ← h.section? "__TEXT" "__eh_frame" with
    | some s => do Frames.read b (← Table.read b s)
    | none => pure []
  return ⟨compact,frames,if h.arch == .x64 then 4 else 3⟩

open Compact (Row)

/-- The unwinder finds the row from each of its addresses. -/
def Tables.Finds (t : Tables) (r : Row) : Prop :=
  ∀ pc, r.found.start ≤ pc → pc < r.stop → t.find pc = some r.found

private theorem Tables.direct {t : Tables} {x : Compact.Index} (compact : t.compact = some x) (o : x.Ordered)
    {r : Row} (mem : some r ∈ x.all) (other : mode r.found.encoding ≠ t.dwarf) : t.Finds r := by
  intro pc low high
  simp only [Tables.find,compact,Option.bind_some,o.row mem low high]
  exact ite_eq_right other

private theorem Tables.deferred {t : Tables} {x : Compact.Index} (compact : t.compact = some x) (o : x.Ordered)
    (d : Frames.Disjoint t.frames) {r : Row} (mem : some r ∈ x.all) (defers : mode r.found.encoding = t.dwarf)
    {g : Frames.Frame} (hit : Frames.lookup t.frames (r.found.encoding%2^24) r.found.start = some g)
    (start : g.start = r.found.start) :
    t.Finds ⟨⟨g.start,r.found.encoding,g.personality,g.lsda,some g.program⟩,min r.stop g.stop⟩ := by
  intro pc low high
  simp only at low high
  have covers : g.covers pc = true := by
    simp only [Frames.Frame.covers,Bool.and_eq_true,decide_eq_true_eq]
    omega
  simp only [Tables.find,compact,Option.bind_some,o.row mem (start ▸ low) (show pc < r.stop by omega)]
  rw [ite_eq_left defers,d.lookup hit covers]
  rfl

/-- An offset over 24 bits is written as zero. Functions with such rows can share
one, since the unwinder then looks for the address in every frame. -/
private theorem Tables.searched {t : Tables} {x : Compact.Index} (compact : t.compact = some x) (o : x.Ordered)
    (d : Frames.Disjoint t.frames) {r : Row} (mem : some r ∈ x.all) (defers : mode r.found.encoding = t.dwarf)
    (zero : r.found.encoding%2^24 = 0) {g : Frames.Frame} (inside : some g ∈ t.frames.map (·.frame))
    (start : r.found.start ≤ g.start) :
    t.Finds ⟨⟨g.start,r.found.encoding,g.personality,g.lsda,some g.program⟩,min r.stop g.stop⟩ := by
  intro pc low high
  simp only at low high
  have covers : g.covers pc = true := by
    simp only [Frames.Frame.covers,Bool.and_eq_true,decide_eq_true_eq]
    omega
  simp only [Tables.find,compact,Option.bind_some,o.row mem (Nat.le_trans start low) (show pc < r.stop by omega)]
  rw [ite_eq_left defers,Frames.lookup,ite_eq_left zero,d.scan inside covers]
  rfl

private theorem Tables.alone {t : Tables} (compact : t.compact = none) (d : Frames.Disjoint t.frames)
    {g : Frames.Frame} (mem : some g ∈ t.frames.map (·.frame)) :
    t.Finds ⟨⟨g.start,t.dwarf*2^24,g.personality,g.lsda,some g.program⟩,g.stop⟩ := by
  intro pc low high
  have covers : g.covers pc = true := by
    simp only [Frames.Frame.covers,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨low,high⟩
  simp only [Tables.find,compact,Option.bind_none,d.scan mem covers]
  rfl

private def Tables.compactRows (t : Tables) (x : Compact.Index) (compact : t.compact = some x)
    (d : Frames.Disjoint t.frames) : Result (List {r : Row // t.Finds r}) := do
  let ⟨o⟩ ← x.check
  let finder ← Frames.Finder.new t.frames
  let rows ← x.all.attach.mapM fun
    | ⟨none,_⟩ => throw "a row of __unwind_info names a missing encoding, personality or exception table"
    | ⟨some r,mem⟩ =>
      if defers : mode r.found.encoding = t.dwarf then
        match finder.lookup d (r.found.encoding%2^24) r.found.start with
        | ⟨none,_⟩ => throw s!"no frame in __eh_frame for the function at {r.found.start}"
        | ⟨some g,hit⟩ => do
          let ⟨start⟩ ← need (g.start = r.found.start) s!"another function's frame for the one at {r.found.start}"
          let first := ⟨_,Tables.deferred compact o d mem defers hit start⟩
          if zero : r.found.encoding%2^24 = 0 then
            return first :: (finder.between r.found.start r.stop).filterMap fun ⟨g,inside⟩ =>
              if low : r.found.start ≤ g.start then some ⟨_,Tables.searched compact o d mem defers zero inside low⟩
              else none
          else return [first]
      else return [⟨r,Tables.direct compact o mem defers⟩]
  return rows.flatten

/-- Whether a pointer leads to a function, here or in another image. -/
def Header.function (h : Header) (b : ByteArray) (pointers : List Pointer) (a : Nat) : Bool :=
  match h.pointer b pointers a with
  | some (.rebase f) => h.code f
  | some (.bind _ _ addend _) => addend == 0
  | none => false

/-- Modes that the unwinder knows for the machine. Zero says that it cannot unwind. -/
def Header.knows (h : Header) (encoding : Nat) : Bool :=
  let m := mode encoding
  if h.arch == .x64 then m ≤ 4 else m == 0 || (2 ≤ m && m ≤ 4)

structure Row.Sound (b : ByteArray) (h : Header) (pointers : List Pointer) (r : Row) : Prop where
  known : h.knows r.found.encoding = true
  code : r.found.encoding = 0 ∨ h.code r.found.start = true
  personality : ∀ p ∈ r.found.personality, h.function b pointers p = true
  /-- The exception table is stored data. -/
  lsda : ∀ l ∈ r.found.lsda, h.code l = false ∧ (h.position l 1).isSome = true

/-- A row that serves the whole function of a frame. Neighbours that
unwind alike can share a row, but not if one of them handles exceptions. -/
def serves (f : Frames.Frame) (r : Row) : Bool :=
  r.found.start ≤ f.start && f.stop ≤ r.stop && r.found.encoding != 0 &&
    r.found.personality == f.personality && r.found.lsda == f.lsda

/-- The rows are what the unwinder finds, and every frame has one. -/
structure Unwinding (b : ByteArray) (h : Header) (pointers : List Pointer) (rows : List Row) : Prop where
  tables : ∃ t, Tables.read b h = .ok t ∧ (∀ r ∈ rows, t.Finds r) ∧
    ∀ f, some f ∈ t.frames.map (·.frame) → ∃ r ∈ rows, serves f r = true
  /-- What the rows name is there. -/
  sound : ∀ r ∈ rows, Row.Sound b h pointers r

private instance (o : Option α) (p : α → Prop) [DecidablePred p] : Decidable (∀ x ∈ o, p x) :=
  match o with
  | none => .isTrue fun _ h => by cases h
  | some a => if h : p a then .isTrue fun _ e => by cases e; exact h else .isFalse fun g => h (g a rfl)

private instance (b h ps r) : Decidable (Row.Sound b h ps r) :=
  decidable_of_iff (h.knows r.found.encoding = true ∧ (r.found.encoding = 0 ∨ h.code r.found.start = true) ∧
    (∀ p ∈ r.found.personality, h.function b ps p = true) ∧
    (∀ l ∈ r.found.lsda, h.code l = false ∧ (h.position l 1).isSome = true))
    ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

def Unwinding.check (b : ByteArray) (h : Header) (pointers : List Pointer) :
    Result {rows : List Row // Unwinding b h pointers rows} :=
  match read : Tables.read b h with
  | .error e => .error e
  | .ok t => do
    let ⟨order⟩ ← need (Frames.apart (Frames.sorted t.frames) = true) "different frames in __eh_frame overlap"
    let d := Frames.disjoint order
    let rows ← match compact : t.compact with
      | some x => t.compactRows x compact d
      | none => return ← finish read ((Frames.sorted t.frames).attach.map fun ⟨g,mem⟩ =>
          ⟨_,Tables.alone compact d (Frames.sorted_mem mem)⟩)
    finish read rows
where
  finish {t : Tables} (read : Tables.read b h = .ok t) (rows : List {r : Row // t.Finds r}) :
      Result {rows : List Row // Unwinding b h pointers rows} := do
    let ⟨sound⟩ ← needAll (rows.map (·.val)) (Row.Sound b h pointers) fun r =>
      s!"the unwind row at {r.found.start} names something that is not there"
    let frames := Frames.sorted t.frames
    let ⟨reach⟩ : PLift (matched serves frames (rows.map (·.val)) = true) ←
      if h : matched serves frames (rows.map (·.val)) = true then pure ⟨h⟩ else
        let start := ((unmatched serves frames (rows.map (·.val))).map (·.start)).getD 0
        throw s!"the frame in __eh_frame of the function at {start} disagrees with its row in __unwind_info"
    return ⟨rows.map (·.val),⟨t,read,fun r mem => by
        obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
        exact s.property,
      fun f mem => matched_mem _ _ reach f (Frames.mem_sorted mem)⟩,sound⟩

def Compact.Row.view (r : Row) : Unwind := ⟨r.found.start,r.found.encoding,r.found.personality,r.found.lsda⟩

end MachoLink.Runtime
