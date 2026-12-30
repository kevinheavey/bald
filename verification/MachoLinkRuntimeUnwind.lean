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

/-- What the check reports for one row of the table. -/
private def Tables.rowsOf (t : Tables) (x : Compact.Index) (compact : t.compact = some x) (d : Frames.Disjoint t.frames)
    (o : x.Ordered) (finder : Frames.Finder t.frames) : {r : Option Row // r ∈ x.all} → Result (List {r : Row // t.Finds r})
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

private def Tables.compactRows (t : Tables) (x : Compact.Index) (compact : t.compact = some x)
    (d : Frames.Disjoint t.frames) : Result (List {r : Row // t.Finds r}) := do
  let ⟨o⟩ ← x.check
  let finder ← Frames.Finder.new t.frames
  let rows ← x.all.attach.mapM (t.rowsOf x compact d o finder)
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

/-- What the unwinder learns from a frame that a row with this encoding defers to. -/
def Frames.Frame.found (g : Frames.Frame) (encoding : Nat) : Found := ⟨g.start,encoding,g.personality,g.lsda,some g.program⟩

/-- The rows have everything that the tables say. `Unwinding` alone would let some be missing. -/
structure Tables.Reported (t : Tables) (rows : List Row) : Prop where
  disjoint : Frames.Disjoint t.frames
  direct : ∀ x, t.compact = some x → ∀ r, some r ∈ x.all → mode r.found.encoding ≠ t.dwarf → r ∈ rows
  /-- A row that defers to a frame. If it names none, it also speaks for the frames of the functions after it. -/
  deferred : ∀ x, t.compact = some x → ∀ r, some r ∈ x.all → mode r.found.encoding = t.dwarf →
    ∃ g, Frames.lookup t.frames (r.found.encoding%2^24) r.found.start = some g ∧ g.start = r.found.start ∧
      ⟨g.found r.found.encoding,min r.stop g.stop⟩ ∈ rows ∧
      (r.found.encoding%2^24 = 0 → ∀ g, some g ∈ t.frames.map (·.frame) → r.found.start < g.start → g.start < r.stop →
        ⟨g.found r.found.encoding,min r.stop g.stop⟩ ∈ rows)
  alone : t.compact = none → ∀ g, some g ∈ t.frames.map (·.frame) → ⟨g.found (t.dwarf*2^24),g.stop⟩ ∈ rows

private theorem Tables.compactRows_has {t : Tables} {x : Compact.Index} {compact : t.compact = some x} {d : Frames.Disjoint t.frames}
    {rows : List {r : Row // t.Finds r}} (h : t.compactRows x compact d = .ok rows) : t.Reported (rows.map (·.val)) := by
  unfold Tables.compactRows at h
  obtain ⟨⟨o⟩,_,h⟩ := bind_ok.mp h
  obtain ⟨finder,new,h⟩ := bind_ok.mp h
  obtain ⟨parts,made,h⟩ := bind_ok.mp h
  cases h
  -- What is made of one row.
  have each : ∀ {l : List {r : Option Row // r ∈ x.all}} {parts}, l.mapM (Tables.rowsOf t x compact d o finder) = .ok parts →
      ∀ r ∈ l, ∃ part ∈ parts, Tables.rowsOf t x compact d o finder r = .ok part := by
    intro l
    induction l with
    | nil => intro parts _ r mem; cases mem
    | cons a l ih =>
      intro parts h r mem
      rw [List.mapM_cons] at h
      obtain ⟨part,one,h⟩ := bind_ok.mp h
      obtain ⟨rest,more,h⟩ := bind_ok.mp h
      cases h
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨part,List.mem_cons_self,one⟩
      · obtain ⟨part',mem',is⟩ := ih more r mem
        exact ⟨part',List.mem_cons_of_mem _ mem',is⟩
  have whole : ∀ {part}, part ∈ parts → ∀ r ∈ part, r.val ∈ parts.flatten.map (·.val) := fun mem r inside =>
    List.mem_map.mpr ⟨r,List.mem_flatten.mpr ⟨_,mem,inside⟩,rfl⟩
  refine ⟨d,fun y hy r mem other => ?_,fun y hy r mem defers => ?_,fun none_ => by simp [none_] at compact⟩
  · obtain rfl : x = y := Option.some.inj (compact.symm.trans hy)
    obtain ⟨part,inside,is⟩ := each made ⟨some r,mem⟩ (List.mem_attach _ _)
    simp only [Tables.rowsOf,dite_eq_right other] at is
    cases is
    exact whole inside _ List.mem_cons_self
  · obtain rfl : x = y := Option.some.inj (compact.symm.trans hy)
    obtain ⟨part,inside,is⟩ := each made ⟨some r,mem⟩ (List.mem_attach _ _)
    simp only [Tables.rowsOf,dite_eq_left defers] at is
    split at is
    · cases is
    · next g hit _ =>
      obtain ⟨⟨start⟩,_,is⟩ := bind_ok.mp is
      refine ⟨g,hit,start,?_⟩
      split at is
      · next zero =>
        cases is
        refine ⟨whole inside _ List.mem_cons_self,fun _ k mem low high => ?_⟩
        obtain ⟨f,between,rfl⟩ := Frames.Finder.between_has new mem low high
        refine whole inside ⟨_,Tables.searched compact o d ‹_› defers zero f.property (Nat.le_of_lt low)⟩ (List.mem_cons_of_mem _ ?_)
        exact List.mem_filterMap.mpr ⟨f,between,by simp only [dite_eq_left (Nat.le_of_lt low)]⟩
      · next nonzero =>
        cases is
        exact ⟨whole inside _ List.mem_cons_self,fun zero => absurd zero nonzero⟩

/-- An image that passes the check is reported with all rows. -/
theorem Unwinding.check_has {b : ByteArray} {h : Header} {pointers : List Pointer} {y : {rows : List Row // Unwinding b h pointers rows}}
    (ok : Unwinding.check b h pointers = .ok y) : ∃ t, Tables.read b h = .ok t ∧ t.Reported y.val := by
  unfold Unwinding.check at ok
  split at ok
  · cases ok
  · next t read =>
    refine ⟨t,read,?_⟩
    have fin : ∀ {rows : List {r : Row // t.Finds r}}, Unwinding.check.finish b h pointers read rows = .ok y → y.val = rows.map (·.val) := by
      intro rows ok
      unfold Unwinding.check.finish at ok
      obtain ⟨⟨sound⟩,_,ok⟩ := bind_ok.mp ok
      dsimp only at ok
      split at ok
      · cases ok; rfl
      · cases ok
    obtain ⟨⟨order⟩,_,ok⟩ := bind_ok.mp ok
    dsimp only at ok
    split at ok
    · next x compact =>
      obtain ⟨rows,made,ok⟩ := bind_ok.mp ok
      rw [fin ok]
      exact Tables.compactRows_has made
    · next compact =>
      rw [fin ok]
      refine ⟨Frames.disjoint order,fun x h => by simp [compact] at h,fun x h => by simp [compact] at h,fun _ g mem => ?_⟩
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨⟨g,Frames.mem_sorted mem⟩,List.mem_attach _ _,rfl⟩,rfl⟩

def Compact.Row.view (r : Row) : Unwind := ⟨r.found.start,r.found.encoding,r.found.personality,r.found.lsda⟩

end MachoLink.Runtime
