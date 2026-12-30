import WasmPlaceLaid
import WasmLinkBald
import WasmLinkAsked
import WasmLinkFilled

/-! Stage `Numbers`, from what layout says of `Assigned`: different things have different numbers, and data is placed as `Placing` says.
Nothing here mentions Rust. See clanker-docs/wasm-link-claim.md. -/
open WasmLink.Meaning
open WasmLink (SymbolKind Space)
namespace WasmNumbers
open WasmPlace (Rules Placing)

abbrev Row := Nat × Nat

/-- Where memory begins and ends, and what is there. `ks` are the segments in their order and `xs` their addresses. -/
structure Memory where
  rules : Rules Row
  low : Nat
  /-- Where the segments end, and where all data ends. -/
  last : Nat
  high : Nat
  ks : List Row
  xs : List Nat
  base : Nat → Option Nat
  rows : List (WasmPlace.Row Row)

/-- What the numbers owe, whoever has one. -/
structure Placed (a : Assigned) (x : Selected) (l : Link) (k : Kept) (m : Memory) : Prop where
  live : a.live = k.live
  items : ∀ kind, kind = .global ∨ kind = .table ∨ kind = .tag → ∀ r q n, a.item kind r = some n → a.item kind q = some n → r = q
  slots : ∀ t u n, a.slot t = some n → a.slot u = some n → t = u
  placing : Placing m.rules m.low (fun _ => none) m.ks m.xs m.last m.base m.rows
  once : m.ks.Nodup
  above : m.last ≤ m.high
  flag : ∀ n, a.made flagName = some n → m.last ≤ n ∧ n+4 ≤ m.high
  /-- Only strings without an alignment are merged. -/
  segment : ∀ f s info bytes fixups, l.segment? f s = some (info, bytes, fixups) → (x.object f, s) ∈ m.ks →
    m.rules.size (x.object f, s) = bytes.size ∧ m.rules.align (x.object f, s) = info.align ∧
      ((m.rules.pool? (x.object f, s)).isSome = true → Segment.strings info = true ∧ info.align = 0)
  data : ∀ r n, a.data r = some n → ∃ i : Nat, m.ks[i]? = some r ∧ m.xs[i]? = some n
  /-- A string is where its segment is, or in a pool. -/
  string : ∀ f s p n info bytes fixups, l.segment? f s = some (info, bytes, fixups) → Segment.strings info = true → a.string (x.object f) s p = some n →
    ∃ (i : Nat) (b : Nat), m.ks[i]? = some (x.object f, s) ∧ m.xs[i]? = some b ∧ p ≤ bytes.size ∧
      match m.rules.pool? (x.object f, s) with
      | none => n = b+p
      | some (j, _) => ∃ c q, m.base j = some c ∧ n = c+q ∧ q+pieceSize true bytes p ≤ m.rules.length j
  stack : ∀ top, a.stackTop = some top → l.options.stackSize ≤ top ∧ (top ≤ m.low ∨ m.high ≤ top-l.options.stackSize)
  table : ∀ o ∈ l.files, (importsOf o.module isTable).size ≠ 0 → o.symbols.all (·.kind != .table) = true → a.table = 0
  low : l.options.movable = false → (m.ks ≠ [] → 0 < m.low) ∧ ∀ t n, a.slot t = some n → 0 < n

/-- **What layout owes for the stage.** Exactly what stays has a number. -/
structure Given (a : Assigned) (x : Selected) (l : Link) (k : Kept) (m : Memory) : Prop extends Placed a x l k m where
  kept : ∀ t, k.things t ↔ (a.number x l t).isSome = true

/-- Numbers of other things can be left out. `Assigned.Covers.kept` gives `kept` for what is left. -/
theorem Placed.only {a : Assigned} {x : Selected} {l : Link} {k : Kept} {m : Memory} (h : Placed a x l k m) : Placed (a.only x l k) x l k m := by
  have some_of : ∀ {p : Prop} {d : Decidable p} {o : Option Nat} {n : Nat}, (if p then o else none) = some n → o = some n := by
    intro p d o n e
    split at e
    · exact e
    · cases e
  exact { h with
    slots := fun t u n ht hu => h.slots t u n (some_of ht) (some_of hu)
    flag := fun n at_ => h.flag n (some_of at_)
    string := fun f s p n info bytes fixups seg strings at_ => h.string f s p n info bytes fixups seg strings (some_of at_)
    low := fun still => ⟨(h.low still).1, fun t n at_ => (h.low still).2 t n (some_of at_)⟩ }

theorem piece_room (strings : Bool) (b : ByteArray) (p : Nat) (le : p ≤ b.size) : p+pieceSize strings b p ≤ b.size := by
  unfold pieceSize
  split
  · omega
  · cases h : (List.range (b.size-p)).find? fun i => b.get! (p+i) == 0 with
    | none => simp; omega
    | some i =>
      have := List.mem_range.mp (List.mem_of_find?_eq_some h)
      simp; omega

variable {a : Assigned} {x : Selected} {l : Link} {k : Kept} {m : Memory} {im : Image}

theorem file_of {f s : Nat} {y} (h : l.segment? f s = some y) : f < l.files.size := by
  unfold Link.segment? at h
  obtain ⟨o, ho, _⟩ := Option.bind_eq_some_iff.mp h
  exact (Array.getElem?_eq_some_iff.mp ho).1

/-- An item of a file, by its own number. -/
theorem item_of {kind : SymbolKind} {f i n : Nat} (h : Assigned.number.item a x l kind f i = some n) :
    ∃ o j, l.files[f]? = some o ∧ o.own kind i = some j ∧ a.item kind (x.object f, j) = some n := by
  unfold Assigned.number.item at h
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨o, j, ho, hj, h⟩

theorem same_item (sel : x.Fits l) {kind : SymbolKind} (one : ∀ r q n, a.item kind r = some n → a.item kind q = some n → r = q) {f i g j n : Nat}
    (h : Assigned.number.item a x l kind f i = some n) (h' : Assigned.number.item a x l kind g j = some n) : f = g ∧ i = j := by
  obtain ⟨o, p, ho, hp, h⟩ := item_of h
  obtain ⟨o', p', ho', hp', h'⟩ := item_of h'
  have := one _ _ _ h h'
  injection this with obj own
  subst own
  have : f = g := sel.apart f g (Array.getElem?_eq_some_iff.mp ho).1 (Array.getElem?_eq_some_iff.mp ho').1 obj
  subst this
  cases ho.symm.trans ho'
  refine ⟨rfl, ?_⟩
  unfold WasmLink.ObjectFile.own at hp hp'
  dsimp only at hp hp'
  split at hp <;> split at hp' <;> simp at hp hp'
  omega

/-- **Different things have different numbers.** -/
theorem distinct (h : Given a x l k m) (fits : a.Fits x l im) (sel : x.Fits l) : ∀ t u n s, im.at t = some n → im.at u = some n →
    t.space? = some s → u.space? = some s → t = u := by
  intro t u n s ht hu st su
  rw [fits.number] at ht hu
  cases t <;> cases u <;> simp only [Thing.space?] at st su <;> try first
    | (cases st; done)
    | (cases su; done)
    | (cases st; cases su; done)
  · obtain ⟨rfl, rfl⟩ := same_item sel (h.items _ (.inl rfl)) ht hu; rfl
  · obtain ⟨rfl, rfl⟩ := same_item sel (h.items _ (.inr (.inl rfl))) ht hu; rfl
  · obtain ⟨rfl, rfl⟩ := same_item sel (h.items _ (.inr (.inr rfl))) ht hu; rfl
  · exact congrArg Thing.slot (h.slots _ _ _ ht hu)

/-- Where a piece of data is: in its segment, or in the pool of that. -/
theorem piece (h : Given a x l k m) (fits : a.Fits x l im) {f s p n : Nat} {info bytes fixups} (at_ : im.at (.data f s p) = some n)
    (seg : l.segment? f s = some (info, bytes, fixups)) : ∃ (i : Nat) (b : Nat), m.ks[i]? = some (x.object f, s) ∧ m.xs[i]? = some b ∧
      (Segment.strings info = false → p = 0 ∧ m.rules.pool? (x.object f, s) = none ∧ n = b) ∧
      match m.rules.pool? (x.object f, s) with
      | none => b ≤ n ∧ n+pieceSize (Segment.strings info) bytes p ≤ b+m.rules.size (x.object f, s) ∧ n = b+p
      | some (j, _) => ∃ c, m.base j = some c ∧ c ≤ n ∧ n+pieceSize (Segment.strings info) bytes p ≤ c+m.rules.length j := by
  rw [fits.number] at at_
  simp only [Assigned.number, seg, Option.bind_eq_bind, Option.bind_some] at at_
  split at at_
  next yes =>
    obtain ⟨i, b, hk, hx, le, where_⟩ := h.string _ _ _ _ _ _ _ seg yes at_
    obtain ⟨size, _⟩ := h.segment _ _ _ _ _ seg (List.mem_of_getElem? hk)
    refine ⟨i, b, hk, hx, by simp [yes], ?_⟩
    have room := piece_room true bytes p le
    split at where_
    next free =>
      subst where_
      rw [yes, size]
      exact ⟨by omega, by omega, rfl⟩
    next j off inside =>
      obtain ⟨c, q, hc, rfl, fit⟩ := where_
      rw [yes]
      exact ⟨c, hc, by omega, by omega⟩
  next no =>
    have no : Segment.strings info = false := by simpa using no
    split at at_
    next zero =>
      subst zero
      obtain ⟨i, hk, hx⟩ := h.data _ _ at_
      obtain ⟨size, _, merged⟩ := h.segment _ _ _ _ _ seg (List.mem_of_getElem? hk)
      have free : m.rules.pool? (x.object f, s) = none := by
        cases e : m.rules.pool? (x.object f, s) with
        | none => rfl
        | some => have := (merged (by simp [e])).1; rw [no] at this; cases this
      refine ⟨i, n, hk, hx, fun _ => ⟨rfl, free, rfl⟩, ?_⟩
      have room := piece_room false bytes 0 (Nat.zero_le _)
      rw [free, no, size]
      exact ⟨by omega, by omega, rfl⟩
    · cases at_

theorem read (h : Given a x l k m) (fits : a.Fits x l im) (sel : x.Fits l) :
    WasmPlace.Read m.rules m.ks m.xs m.base (fun f s => (x.object f, s)) l im where
  data := by
    intro f s p n y at_ span
    simp only [Link.span?, Option.map_eq_some_iff] at span
    obtain ⟨⟨info, bytes, fixups⟩, seg, rfl⟩ := span
    obtain ⟨i, b, hk, hx, _, where_⟩ := piece h fits at_ seg
    refine ⟨i, b, hk, hx, ?_⟩
    split at where_
    next free => rw [free]; exact ⟨where_.1, where_.2.1⟩
    next j off inside => rw [inside]; exact where_
  apart := by
    intro f s g t sf sg _ _ same
    obtain ⟨_, sf⟩ := Option.isSome_iff_exists.mp sf
    obtain ⟨_, sg⟩ := Option.isSome_iff_exists.mp sg
    injection same with obj own
    rw [sel.apart f g (file_of sf) (file_of sg) obj, own]
  strings := by
    intro f s y mem pooled seg
    exact ((h.segment f s y.1 y.2.1 y.2.2 seg mem).2.2 pooled).1
  whole := by
    intro f s p some_ y seg no
    obtain ⟨n, at_⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨_, _, _, _, plain, _⟩ := piece h fits at_ (info := y.1) (bytes := y.2.1) (fixups := y.2.2) seg
    exact (plain no).1

/-- **Stage `Numbers`.** -/
theorem numbers (h : Given a x l k m) (fits : a.Fits x l im) (sel : x.Fits l) (named : Named l im m.low m.high) : Numbers l k im := by
  obtain ⟨blocks, home, laid⟩ := WasmPlace.laid h.placing h.once (read h fits sel) h.above (fun n at_ => h.flag n (by
    rw [fits.number] at at_; exact at_))
  have outside : ∀ top, im.stackTop = some top → l.options.stackSize ≤ top ∧ (top ≤ m.low ∨ m.high ≤ top-l.options.stackSize) := by
    rw [fits.stackTop]; exact h.stack
  exact {
    all := fun t => by rw [fits.number]; exact h.kept t
    live := fits.live.trans h.live
    distinct := distinct h fits sel
    apart := fun _ _ _ _ _ _ ht hu ne hx hy => laid.apart ht hu ne hx hy
    stack := fun _ _ _ _ ht hx hs => laid.stack hs outside ht hx
    table := by rw [fits.table]; exact h.table
    aligned := by
      intro f s n info bytes fixups at_ seg
      obtain ⟨i, b, hk, hx, _, where_⟩ := piece h fits at_ seg
      obtain ⟨_, align, merged⟩ := h.segment _ _ _ _ _ seg (List.mem_of_getElem? hk)
      rcases h.placing.at_ hk hx with ⟨free, least, _⟩ | ⟨j, off, _, inside, _⟩
      · rw [free] at where_
        have : n = b := by have := where_.2.2; omega
        rw [this, ← align]
        exact least
      · rw [(merged (by simp [inside])).2]
        simp [Nat.mod_one]
    address := by
      intro still t n at_ which
      obtain ⟨pos, slots⟩ := h.low still
      cases t with
      | data f s p =>
        have num := at_
        rw [fits.number] at num
        obtain ⟨y, seg, _⟩ := Option.bind_eq_some_iff.mp num
        have := (laid.within at_ (x := ⟨some (.data f s p), n, pieceSize (Segment.strings y.1) y.2.1 p, Segment.strings y.1⟩) (by
          simp [Link.span?, seg])).1
        obtain ⟨i, _, hk, _⟩ := piece h fits at_ seg
        exact Nat.lt_of_lt_of_le (pos fun none_ => by rw [none_] at hk; simp at hk) this
      | slot u => rw [fits.number] at at_; exact slots _ _ at_
      | _ => cases which
    marks := laid.marks named }

/-- **What stage `Data` asks of memory** (`Roomy`), of module `w`. Its memory holds all data, and it is a movable one if the options say so. A loader aligns that
as `dylink.0` says, which has to suffice for each segment. -/
theorem roomy (h : Given a x l k m) (fits : a.Fits x l im) (sel : x.Fits l) {w : WasmLink.Module} (movable : isMovable w = l.options.movable)
    (size : m.high ≤ memorySize w) (align : isMovable w = true → ∀ r ∈ m.ks, m.rules.align r ≤ memoryAlign w) : Roomy l im w where
  movable := movable
  room f s p n info bytes fixups at_ seg := by
    obtain ⟨blocks, home, laid⟩ := WasmPlace.laid h.placing h.once (read h fits sel) h.above (fun n at_ => h.flag n (by
      rw [fits.number] at at_; exact at_))
    have := (laid.within at_ (x := ⟨some (.data f s p), n, pieceSize (Segment.strings info) bytes p, Segment.strings info⟩) (by
      simp [Link.span?, seg])).2
    exact Nat.le_trans this size
  align f s p n info bytes fixups at_ seg moves := by
    obtain ⟨i, b, hk, _⟩ := piece h fits at_ seg
    have mem := List.mem_of_getElem? hk
    rw [← (h.segment _ _ _ _ _ seg mem).2.1]
    exact align moves _ mem

#print axioms roomy
#print axioms Placed.only
#print axioms distinct
#print axioms numbers
end WasmNumbers
