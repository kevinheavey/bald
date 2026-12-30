import WasmLinkStages

/-! What a linker's layout of memory has to say for stage `Numbers`, in plain terms. See clanker-docs/wasm-link-claim.md.

`Blocks` are ranges of memory one after another: a data segment on its own, or strings that several segments share. `Laid` says that
each segment and string is in a block. That is what Bald's Rust is proved to return, and `Laid.apart` and those after it are the parts
of `Numbers` that follow. Nothing here mentions Rust. -/
namespace WasmLink.Meaning

/-- A range of memory. -/
structure Block where
  start : Nat
  size : Nat
  deriving Repr, DecidableEq

/-- Blocks in the order of their addresses, none before `low` or beyond `high`. -/
def Blocks : Nat → List Block → Nat → Prop
  | low, [], high => low ≤ high
  | low, b :: rest, high => low ≤ b.start ∧ Blocks (b.start+b.size) rest high

theorem Blocks.le {low high bs} (h : Blocks low bs high) : low ≤ high := by
  induction bs generalizing low with
  | nil => exact h
  | cons b rest ih =>
    have := ih h.2
    have := h.1
    omega

theorem Blocks.mem {low high bs} (h : Blocks low bs high) {b} (mem : b ∈ bs) : low ≤ b.start ∧ b.start+b.size ≤ high := by
  induction bs generalizing low with
  | nil => simp at mem
  | cons c rest ih =>
    have first := h.1
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨first, h.2.le⟩
    · have := ih h.2 mem
      omega

theorem Blocks.append {low mid high bs cs} (h : Blocks low bs mid) (k : Blocks mid cs high) : Blocks low (bs ++ cs) high := by
  induction bs generalizing low with
  | nil =>
    cases cs with
    | nil => exact Nat.le_trans h k
    | cons c rest => exact ⟨Nat.le_trans h k.1, k.2⟩
  | cons b rest ih => exact ⟨h.1, ih h.2⟩

theorem Blocks.lower {low low' high bs} (h : Blocks low bs high) (le : low' ≤ low) : Blocks low' bs high := by
  cases bs with
  | nil => exact Nat.le_trans le h
  | cons b rest => exact ⟨Nat.le_trans le h.1, h.2⟩

/-- Two of them, at different places in the list, do not overlap. -/
theorem Blocks.apart {low high bs} (h : Blocks low bs high) {i j : Nat} {b c} (hb : bs[i]? = some b) (hc : bs[j]? = some c) (ne : i ≠ j) :
    b.start+b.size ≤ c.start ∨ c.start+c.size ≤ b.start := by
  induction bs generalizing low i j with
  | nil => simp at hb
  | cons d rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl ne
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
        subst hb
        exact .inl (h.2.mem (List.mem_of_getElem? (by simpa using hc))).1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        exact .inr (h.2.mem (List.mem_of_getElem? (by simpa using hb))).1
      | succ j => exact ih h.2 (by simpa using hb) (by simpa using hc) (by omega)

/-- Where everything in memory is. `home` is the block of a segment, by its place in `blocks`. -/
structure Laid (l : Link) (im : Image) (low high : Nat) (blocks : List Block) (home : Nat → Nat → Option Nat) : Prop where
  ordered : Blocks low blocks high
  /-- What a number covers is within the block of its segment. -/
  inside : ∀ f s p n x, im.at (.data f s p) = some n → l.span? (.data f s p) n = some x →
    ∃ (i : Nat) (b : Block), home f s = some i ∧ blocks[i]? = some b ∧ b.start ≤ n ∧ n+x.size ≤ b.start+b.size
  /-- Only strings share a block. -/
  own : ∀ f s g t i, home f s = some i → home g t = some i → (f, s) ≠ (g, t) →
    ∀ a b, l.segment? f s = some a → l.segment? g t = some b → Segment.strings a.1 = true ∧ Segment.strings b.1 = true
  /-- Other segments are placed as a whole. -/
  whole : ∀ f s p, (im.at (.data f s p)).isSome = true → ∀ a, l.segment? f s = some a → Segment.strings a.1 = false → p = 0
  /-- The word that marks shared memory as filled has a block that no segment has. -/
  flag : ∀ n, im.at (.made flagName) = some n → ∃ i : Nat, blocks[i]? = some ⟨n, 4⟩ ∧ ∀ f s, home f s ≠ some i

namespace Laid
variable {l : Link} {im : Image} {low high : Nat} {blocks : List Block} {home : Nat → Nat → Option Nat}

/-- What takes memory is part of a segment, or the flag. -/
private theorem cases_span {t : Thing} {n x} (h : l.span? t n = some x) :
    (∃ f s p info bytes fixups, t = .data f s p ∧ l.segment? f s = some (info, bytes, fixups) ∧ x.start = n ∧
      x.shared = Segment.strings info) ∨ (t = .made flagName ∧ x.start = n ∧ x.size = 4) := by
  cases t with
  | data f s p =>
    simp only [Link.span?, Option.map_eq_some_iff] at h
    obtain ⟨⟨info, bytes, fixups⟩, hs, rfl⟩ := h
    exact .inl ⟨f, s, p, info, bytes, fixups, rfl, hs, rfl, rfl⟩
  | made name =>
    simp only [Link.span?] at h
    split at h
    · next eq => cases h; exact .inr ⟨by rw [eq], rfl, rfl⟩
    · cases h
  | _ => simp [Link.span?] at h

/-- Everything lies between the two ends. -/
theorem within (h : Laid l im low high blocks home) {t : Thing} {n x} (at_ : im.at t = some n) (span : l.span? t n = some x) :
    low ≤ x.start ∧ x.start+x.size ≤ high := by
  rcases cases_span span with ⟨f, s, p, _, _, _, rfl, _, start, _⟩ | ⟨rfl, start, size⟩
  · obtain ⟨i, b, _, hb, lo, hi⟩ := h.inside f s p n x at_ span
    have := h.ordered.mem (List.mem_of_getElem? hb)
    omega
  · obtain ⟨i, hb, _⟩ := h.flag n at_
    have := h.ordered.mem (List.mem_of_getElem? hb)
    simp only at this
    omega

/-- **`Numbers.apart`.** -/
theorem apart (h : Laid l im low high blocks home) {t u : Thing} {a b x y} (ht : im.at t = some a) (hu : im.at u = some b) (ne : t ≠ u)
    (hx : l.span? t a = some x) (hy : l.span? u b = some y) : Apart x y := by
  rcases cases_span hx with ⟨f, s, p, info, bytes, fixups, rfl, seg, sx, shx⟩ | ⟨rfl, sx, zx⟩ <;>
  rcases cases_span hy with ⟨g, r, q, info', bytes', fixups', rfl, seg', sy, shy⟩ | ⟨rfl, sy, zy⟩
  · by_cases strings : Segment.strings info = true ∧ Segment.strings info' = true
    · exact .inr (.inr (.inr (.inr ⟨shx.trans strings.1, shy.trans strings.2⟩)))
    obtain ⟨i, c, hi, hc, lo, up⟩ := h.inside _ _ _ _ _ ht hx
    obtain ⟨j, d, hj, hd, lo', up'⟩ := h.inside _ _ _ _ _ hu hy
    have far : i ≠ j := by
      rintro rfl
      by_cases same : (f, s) = (g, r)
      · cases same
        cases seg.symm.trans seg'
        have plain : Segment.strings info = false := by simpa using strings
        have p0 := h.whole f s p (by simp [ht]) _ seg plain
        have q0 := h.whole f s q (by simp [hu]) _ seg plain
        exact ne (by rw [p0, q0])
      · exact strings (h.own _ _ _ _ _ hi hj same _ _ seg seg')
    have := h.ordered.apart hc hd far
    unfold Apart
    omega
  · obtain ⟨i, c, hi, hc, lo, up⟩ := h.inside _ _ _ _ _ ht hx
    obtain ⟨j, hd, none⟩ := h.flag _ hu
    have := h.ordered.apart hc hd (by rintro rfl; exact none _ _ hi)
    simp only at this
    unfold Apart
    omega
  · obtain ⟨i, c, hi, hc, lo, up⟩ := h.inside _ _ _ _ _ hu hy
    obtain ⟨j, hd, none⟩ := h.flag _ ht
    have := h.ordered.apart hc hd (by rintro rfl; exact none _ _ hi)
    simp only at this
    unfold Apart
    omega
  · exact absurd rfl ne

/-- **`Numbers.stack`**, for a stack before or after all of it. -/
theorem stack (h : Laid l im low high blocks home) {s : Span} (hs : l.stack im = some s)
    (outside : ∀ top, im.stackTop = some top → l.options.stackSize ≤ top ∧ (top ≤ low ∨ high ≤ top-l.options.stackSize))
    {t : Thing} {a x} (ht : im.at t = some a) (hx : l.span? t a = some x) : Apart x s := by
  simp only [Link.stack, Option.map_eq_some_iff] at hs
  obtain ⟨top, htop, rfl⟩ := hs
  have := outside top htop
  have := h.within ht hx
  unfold Apart
  simp only
  omega

end Laid

/-- The things of an index space, or the table entries, are numbered by their places in a list. -/
def Listed (im : Image) (s : Space) : Prop :=
  ∃ (first : Nat) (things : List Thing), ∀ t n, t.space? = some s → im.at t = some n → first ≤ n ∧ things[n-first]? = some t

theorem Listed.distinct {im : Image} {s : Space} (h : Listed im s) {t u : Thing} {n} (ht : im.at t = some n) (hu : im.at u = some n)
    (st : t.space? = some s) (su : u.space? = some s) : t = u := by
  obtain ⟨first, things, h⟩ := h
  exact Option.some.inj ((h t n st ht).2.symm.trans (h u n su hu).2)

/-- What the linker's own names stand for, by the edges of memory. The last two names are about some of the data only. -/
structure Named (l : Link) (im : Image) (low high : Nat) : Prop where
  heap : ∀ n, im.at (.made "__heap_base") = some n → high ≤ n ∧ ∀ top, im.stackTop = some top → top ≤ n
  data : ∀ n, im.at (.made "__data_end") = some n → high ≤ n
  start : ∀ n, im.at (.made "__global_base") = some n → n ≤ low
  top : ∀ n, im.at (.made "__stack_high") = some n → im.stackTop = some n
  bottom : ∀ n, im.at (.made "__stack_low") = some n → im.stackTop = some (n+l.options.stackSize)
  table : ∀ n, im.at (.made "__indirect_function_table") = some n → n = im.table
  first : ∀ n, im.at (.made "__rodata_start") = some n → ∀ t a s, im.at t = some a → l.readOnly t = true → l.span? t a = some s → n ≤ s.start
  last : ∀ n, im.at (.made "__rodata_end") = some n → ∀ t a s, im.at t = some a → l.readOnly t = true → l.span? t a = some s → s.start+s.size ≤ n

/-- **`Numbers.marks`.** -/
theorem Laid.marks {l : Link} {im : Image} {low high : Nat} {blocks : List Block} {home : Nat → Nat → Option Nat} (h : Laid l im low high blocks home)
    (named : Named l im low high) (name : String) (n : Nat) (at_ : im.at (.made name) = some n) : l.Marks im n name := by
  have ends : high ≤ n → ∀ t a s, im.at t = some a → l.span? t a = some s → s.start+s.size ≤ n :=
    fun le _ _ _ ht hs => Nat.le_trans (h.within ht hs).2 le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact ⟨ends (named.heap n at_).1, (named.heap n at_).2⟩
  · exact ends (named.data n at_)
  · exact fun _ _ _ ht hs => Nat.le_trans (named.start n at_) (h.within ht hs).1
  · exact named.first n at_
  · exact named.last n at_
  · exact named.top n at_
  · exact named.bottom n at_
  · exact named.table n at_

/-- **`Numbers`** from what layout says of each table of numbers. -/
theorem numbers_of {l : Link} {k : Kept} {im : Image} {low high : Nat} {blocks : List Block} {home : Nat → Nat → Option Nat}
    (all : ∀ t, k.things t ↔ (im.at t).isSome = true) (live : im.live = k.live)
    (listed : ∀ s, Listed im s) (laid : Laid l im low high blocks home)
    (outside : ∀ top, im.stackTop = some top → l.options.stackSize ≤ top ∧ (top ≤ low ∨ high ≤ top-l.options.stackSize))
    (table : ∀ o ∈ l.files, (importsOf o.module isTable).size ≠ 0 → o.symbols.all (·.kind != .table) = true → im.table = 0)
    (aligned : ∀ f s n info bytes fixups, im.at (.data f s 0) = some n → l.segment? f s = some (info, bytes, fixups) → n%2^info.align = 0)
    (address : l.options.movable = false → ∀ t n, im.at t = some n → (match t with | .data .. | .slot _ => True | _ => False) → 0 < n)
    (named : Named l im low high) : Numbers l k im where
  all
  live
  distinct := fun _ _ _ s ht hu st su => (listed s).distinct ht hu st su
  apart := fun _ _ _ _ _ _ ht hu ne hx hy => laid.apart ht hu ne hx hy
  stack := fun _ _ _ _ ht hx hs => laid.stack hs outside ht hx
  table
  aligned
  address
  marks := laid.marks named

#print axioms Laid.marks
#print axioms numbers_of

end WasmLink.Meaning
