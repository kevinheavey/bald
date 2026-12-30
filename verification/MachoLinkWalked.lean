import MachoLinkMade
import MachoLinkBaldPieces
import MachoLinkBald

/-! What `-dead_strip` keeps, from the atoms that Bald's walk marks to the stage `Keeps`. See clanker-docs/macho-link-claim.md.

Bald cuts sections into pieces of its own, which can be larger than those of the claim. `around_whole` says which of them has a piece of the claim.
`Walked` has the marks and what the walk goes by, and `Walked.Closed` is what it makes true of them. -/
namespace MachoLink
open CoreLink

namespace Read

/-- `lastBefore` finds a start that is not after `p`, though the next one is. -/
private theorem lastBefore_is {start : Nat → Nat} {n p : Nat} (some_ : 0 < n) (first : start 0 ≤ p) :
    let k := lastBefore start n p
    k < n ∧ start k ≤ p ∧ (k+1 < n → p < start (k+1)) := by
  -- After `i` turns the search is between `low` and `high`.
  let Within (i : Nat) (low high : Nat) : Prop := low < high ∧ high ≤ n ∧ start low ≤ p ∧ (high < n → p < start high) ∧ (high-low-1)*2^i < n
  have small : n < 2^(n.log2+1) := Nat.lt_log2_self
  have done_ : ∀ low high, Within (n.log2+1) low high → low < n ∧ start low ≤ p ∧ (low+1 < n → p < start (low+1)) := by
    rintro low high ⟨a,b,c,d,e⟩
    have : high = low+1 := by
      rcases Nat.lt_or_ge (low+1) high with lt | ge
      · have : 1*2^(n.log2+1) ≤ (high-low-1)*2^(n.log2+1) := Nat.mul_le_mul_right _ (by omega)
        omega
      · omega
    subst this
    exact ⟨by omega,c,d⟩
  unfold lastBefore
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have := loop_run (P := fun before (s : Nat × Nat) => Within before.length s.1 s.2) (xs := List.range' 0 [:n.log2+1].size) (b := (0,n))
    (f := fun _ s => if s.1+1 < s.2 then if start ((s.1+s.2)/2) ≤ p then pure (.yield ((s.1+s.2)/2,s.2)) else pure (.yield (s.1,(s.1+s.2)/2)) else pure (.yield (s.1,s.2)))
    ⟨some_,Nat.le_refl _,first,fun h => absurd h (Nat.lt_irrefl _),by simp; omega⟩ ?_
  · exact done_ _ _ (by simpa [Std.Legacy.Range.size] using this)
  · rintro before x after ⟨low,high⟩ _ ⟨a,b,c,d,e⟩
    dsimp only at a b c d e ⊢
    rw [List.length_append,List.length_singleton]
    by_cases more : low+1 < high
    · have half : ∀ m, 2*(m-1) ≤ high-low-1 → (m-1)*2^(before.length+1) < n := fun m h => by
        rw [Nat.pow_succ,Nat.mul_comm (2^_) 2,← Nat.mul_assoc]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) e
      by_cases le : start ((low+high)/2) ≤ p
      · refine ⟨_,by simp only [more,le,ite_true]; rfl,by dsimp only; omega,b,le,d,?_⟩
        exact half (high-(low+high)/2) (by omega)
      · refine ⟨_,by simp only [more,le,ite_true,ite_false]; rfl,by dsimp only; omega,by dsimp only; omega,c,fun _ => Nat.lt_of_not_le le,?_⟩
        exact half ((low+high)/2-low) (by omega)
    · refine ⟨_,by simp only [more,ite_false]; rfl,a,b,c,d,?_⟩
      rw [show high-low-1 = 0 by omega,Nat.zero_mul]
      exact some_

/-- Of pieces that follow each other, a later one starts after an earlier one ends. -/
theorem tiles_before {size : Nat} : ∀ {xs : List (Nat × Nat)} {p i j : Nat} {x y : Nat × Nat}, Tiles size p xs → xs[i]? = some x → xs[j]? = some y → i < j →
    x.1+x.2 ≤ y.1 := by
  have low : ∀ {xs : List (Nat × Nat)} {p j : Nat} {y : Nat × Nat}, Tiles size p xs → xs[j]? = some y → p ≤ y.1 := by
    intro xs
    induction xs with
    | nil => intro p j y _ h; simp at h
    | cons x xs ih =>
      intro p j y t h
      cases j with
      | zero => cases h; exact Nat.le_of_eq t.1.symm
      | succ j => exact Nat.le_trans (Nat.le_add_right _ _) (ih t.2 (by simpa using h))
  intro xs
  induction xs with
  | nil => intro p i j x y _ h; simp at h
  | cons x xs ih =>
    intro p i j a b t ha hb lt
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => cases ha; rw [t.1]; exact low t.2 (by simpa using hb)
      | succ i => exact ih t.2 (by simpa using ha) (by simpa using hb) (by omega)

theorem tiles_end {size : Nat} : ∀ {xs : List (Nat × Nat)} {p i : Nat} {x : Nat × Nat}, Tiles size p xs → xs[i]? = some x → x.1+x.2 ≤ size ∧ (i+1 = xs.length → x.1+x.2 = size) := by
  intro xs
  induction xs with
  | nil => intro p i x _ h; simp at h
  | cons y xs ih =>
    intro p i x t h
    have rest : ∀ {xs : List (Nat × Nat)} {p}, Tiles size p xs → p ≤ size := by
      intro xs
      induction xs with
      | nil => intro p t; exact Nat.le_of_eq t
      | cons z zs ih => intro p t; exact Nat.le_trans (Nat.le_add_right _ _) (ih t.2)
    cases i with
    | zero =>
      cases h
      refine ⟨by rw [t.1]; exact rest t.2,fun e => ?_⟩
      have : xs = [] := by simpa using e
      subst this
      rw [t.1]; exact t.2
    | succ i =>
      obtain ⟨a,b⟩ := ih t.2 (by simpa using h)
      exact ⟨a,fun e => b (by simpa using e)⟩

/-- **The atom at an offset.** At the border of two it is the later one. -/
theorem atom_around {size : Nat} {atoms : Array Atom} {off k : Nat} (tiles : Tiles size 0 (atoms.toList.map fun a => (a.start,a.size))) (h : atomAt atoms off = some k) :
    ∃ a, atoms[k]? = some a ∧ a.start ≤ off ∧ (off < a.start+a.size ∨ off = size ∧ a.start+a.size = size ∧ k+1 = atoms.size) := by
  obtain ⟨a,ha,low,high⟩ := atomAt_contains h
  refine ⟨a,ha,low,?_⟩
  have lt : k < atoms.size := (Array.getElem?_eq_some_iff.mp ha).1
  have get : ∀ {i : Nat} {b : Atom}, atoms[i]? = some b → (atoms.toList.map fun a => (a.start,a.size))[i]? = some (b.start,b.size) := fun e => by
    rw [List.getElem?_map,Array.getElem?_toList,e]; rfl
  have zero : atoms[0]!.start ≤ off := by
    have e : atoms[0]? = some atoms[0]! := by rw [Array.getElem?_eq_getElem (by omega),getElem!_pos atoms 0 (by omega)]
    have : atoms[0]!.start = 0 := by
      cases h : atoms.toList with
      | nil => simp at h; simp [h] at lt
      | cons x xs =>
        rw [h] at tiles
        have : atoms[0]? = some x := by rw [← Array.getElem?_toList,h]; rfl
        rw [e] at this
        cases this
        exact tiles.1
    omega
  obtain ⟨_,_,next⟩ := lastBefore_is (start := (atoms[·]!.start)) (n := atoms.size) (p := off) (by omega) zero
  have same : k = lastBefore (atoms[·]!.start) atoms.size off := by
    unfold atomAt at h
    simp only at h
    split at h
    · split at h
      · exact (Option.some.inj h).symm
      · cases h
    · cases h
  rw [← same] at next
  rcases Nat.lt_or_ge (k+1) atoms.size with more | ge
  · have e : atoms[k+1]? = some atoms[k+1]! := by rw [Array.getElem?_eq_getElem more,getElem!_pos atoms _ more]
    have after := next more
    -- The next one starts where this one ends.
    have : ∀ {xs : List (Nat × Nat)} {p i : Nat} {x y : Nat × Nat}, Tiles size p xs → xs[i]? = some x → xs[i+1]? = some y → y.1 = x.1+x.2 := by
      intro xs
      induction xs with
      | nil => intro p i x y _ h; simp at h
      | cons z zs ih =>
        intro p i x y t hx hy
        cases i with
        | zero =>
          cases hx
          cases zs with
          | nil => simp at hy
          | cons w ws => cases hy; rw [t.1]; exact t.2.1
        | succ i => exact ih t.2 (by simpa using hx) (by simpa using hy)
    have := this tiles (get ha) (get e)
    dsimp only at this
    exact .inl (by omega)
  · have last := (tiles_end tiles (get ha)).2 (by simp; omega)
    dsimp only at last
    rcases Nat.lt_or_ge off (a.start+a.size) with h | h
    · exact .inl h
    · exact .inr ⟨by omega,last,by omega⟩

end Read

namespace Bald

/-- Where a piece ends before the section does, one with a byte starts. -/
theorem follow_firm {size : Nat} : ∀ {ps : List Piece} {p : Nat}, Follow size p ps → p < size → ∃ c m, (p,c,m) ∈ ps ∧ p < c
  | [], p, f, lt => by have : p = size := f; omega
  | x :: ps, p, f, lt => by
    obtain ⟨a,b,n⟩ := x
    obtain ⟨rfl,le,rest⟩ := f
    rcases Nat.eq_or_lt_of_le le with e | h
    · subst e
      obtain ⟨c,m,mem,h⟩ := follow_firm rest lt
      exact ⟨c,m,List.mem_cons_of_mem _ mem,h⟩
    · exact ⟨b,n,List.mem_cons_self,h⟩

theorem next_firm {size : Nat} : ∀ {ps : List Piece} {p : Nat}, Follow size p ps → ∀ {q}, q ∈ ps → q.2.1 < size → ∃ c m, (q.2.1,c,m) ∈ ps ∧ q.2.1 < c
  | x :: ps, p, f, q, mem, lt => by
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨c,m,mem,h⟩ := follow_firm f.2.2 lt
      exact ⟨c,m,List.mem_cons_of_mem _ mem,h⟩
    · obtain ⟨c,m,mem,h⟩ := next_firm f.2.2 mem lt
      exact ⟨c,m,List.mem_cons_of_mem _ mem,h⟩

/-- The last piece ends with the section. -/
theorem last_end {size : Nat} : ∀ {ps : List Piece} {p : Nat} {q : Piece}, Follow size p ps → ps.getLast? = some q → q.2.1 = size := by
  intro ps
  induction ps with
  | nil => intro p q _ h; simp at h
  | cons x xs ih =>
    intro p q f h
    cases xs with
    | nil => cases h; exact f.2.2
    | cons y ys => exact ih f.2.2 (by rw [List.getLast?_cons_cons] at h; exact h)

/-- A piece with a byte, or the only one. A symbol at the end of a section has an empty piece in Bald, and the Lean linker leaves it to the last atom. -/
def Firm (ps : List Piece) (q : Piece) : Prop := q.1 < q.2.1 ∨ ps = [q]

/-- **Where Bald's pieces start, the claim's do as well.** Bald can leave some together. -/
def Coarse (atoms : Array Atom) (ps : List Piece) : Prop := ∀ q ∈ ps, Firm ps q → ∃ (i : Nat) (a : Atom), atoms[i]? = some a ∧ a.start = q.1

/-- Around an offset, and firm. -/
def Holds (ps : List Piece) (off n : Nat) : Prop := ∃ a b, (a,b,n) ∈ ps ∧ a ≤ off ∧ (off < b ∨ ps.getLast? = some (a,b,n)) ∧ Firm ps (a,b,n)

/-- Then the piece around an offset has the whole piece of the claim that is there. -/
theorem around_whole {size off n k : Nat} {atoms : Array Atom} {ps : List Piece} (tiles : Read.Tiles size 0 (atoms.toList.map fun a => (a.start,a.size)))
    (follow : Follow size 0 ps) (coarse : Coarse atoms ps) {t : Atom} (ht : atoms[k]? = some t) (low : t.start ≤ off)
    (high : off < t.start+t.size ∨ off = size ∧ t.start+t.size = size ∧ k+1 = atoms.size) (around : Holds ps off n) :
    ∃ a b, (a,b,n) ∈ ps ∧ a ≤ t.start ∧ t.start+t.size ≤ b := by
  obtain ⟨a,b,mem,le,inside,firm⟩ := around
  have get : ∀ {i : Nat} {c : Atom}, atoms[i]? = some c → (atoms.toList.map fun a => (a.start,a.size))[i]? = some (c.start,c.size) := fun e => by
    rw [List.getElem?_map,Array.getElem?_toList,e]; rfl
  have ends := (Read.tiles_end tiles (get ht)).1
  dsimp only at ends
  refine ⟨a,b,mem,?_,?_⟩
  · obtain ⟨i,c,hc,start⟩ := coarse _ mem firm
    dsimp only at start
    rw [← start]
    rcases Nat.lt_trichotomy i k with lt | rfl | gt
    · have := Read.tiles_before tiles (get hc) (get ht) lt
      dsimp only at this; omega
    · cases ht.symm.trans hc; exact Nat.le_refl _
    · have := Read.tiles_before tiles (get ht) (get hc) gt
      have lt := (Array.getElem?_eq_some_iff.mp hc).1
      dsimp only at this; omega
  · rcases Nat.lt_or_ge b size with short | long
    case inr => omega
    · obtain ⟨c,m,next,longer⟩ := next_firm follow mem short
      dsimp only at next longer
      obtain ⟨i,d,hd,start⟩ := coarse _ next (.inl longer)
      dsimp only at start
      rcases inside with inside | last
      · rcases Nat.lt_trichotomy i k with lt | rfl | gt
        · have := Read.tiles_before tiles (get hd) (get ht) lt
          dsimp only at this; omega
        · cases ht.symm.trans hd; omega
        · have := Read.tiles_before tiles (get ht) (get hd) gt
          dsimp only at this; omega
      · have := last_end follow last
        dsimp only at this; omega

/-! ## What records refer to -/

open Read

/-- Whether a record has the addend of the next one. -/
def carries (arch : Arch) (r : Reloc.Record) : Bool := arch != .x64 && r.code == Reloc.ADDEND

private theorem carries_code {arch : Arch} {r : Reloc.Record} : carries arch r = true ↔ some r.code = addendCode arch := by
  cases arch <;> simp [carries,addendCode,Reloc.ADDEND]

theorem target_cases {r : Reloc.Record} {sections : Nat} {numbers : Array (Option Nat)} {t : Target} (h : (raw r).target sections numbers = .ok t) :
    (r.external = true ∧ ∃ i, numbers[r.number]? = some (some i) ∧ t = .symbol i) ∨
      (r.external = false ∧ 0 < r.number ∧ r.number ≤ sections ∧ t = .section_ (r.number-1)) := by
  unfold Raw.target at h
  cases e : r.external
  · simp only [raw,e,Bool.false_eq_true,ite_false] at h
    obtain ⟨_,test,h⟩ := bind_ok.mp h
    have test := require_ok.mp test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    cases h
    exact .inr ⟨rfl,test.1,test.2,rfl⟩
  · simp only [raw,e,ite_true] at h
    split at h
    · rename_i row at_
      split at h
      · rename_i i
        cases h
        exact .inl ⟨rfl,i,at_,rfl⟩
      · cases h
    · cases h

/-- **Each target of a fixup is that of a record.** -/
theorem joined_from {arch : Arch} {resolve : Raw → Result Target} : ∀ {rs : List Reloc.Record} {pending : Option Pending} {fs : List Fixup},
    joined arch resolve pending (rs.map raw) = .ok fs → ∀ y ∈ fs, (∃ r ∈ rs, carries arch r = false ∧ resolve (raw r) = .ok y.target) ∧
      ∀ t, y.kind.minus = some t → (∃ r ∈ rs, carries arch r = false ∧ resolve (raw r) = .ok t) ∨ pending.bind (·.minus) = some t := by
  intro rs
  induction rs with
  | nil =>
    intro pending fs h y m
    unfold joined at h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases h; cases m
  | cons r rs ih =>
    intro pending fs h y m
    rw [List.map_cons] at h
    unfold joined at h
    obtain ⟨x,join,h⟩ := bind_ok.mp h
    unfold joinRecord at join
    obtain ⟨_,_,join⟩ := bind_ok.mp join
    have later : ∀ {s t}, (∃ r ∈ rs, carries arch r = false ∧ resolve (raw r) = .ok s) → s = t → ∃ q ∈ r :: rs, carries arch q = false ∧ resolve (raw q) = .ok t := by
      rintro s t ⟨q,mem,rest⟩ rfl; exact ⟨q,List.mem_cons_of_mem _ mem,rest⟩
    split at join
    · rename_i add
      obtain ⟨_,_,join⟩ := bind_ok.mp join
      cases join
      obtain ⟨a,b⟩ := ih h y m
      exact ⟨later a rfl,fun t e => (b t e).elim (fun a => .inl (later a rfl)) (fun e => by cases e)⟩
    · rename_i plain
      have plain : carries arch r = false := by
        rw [← Bool.not_eq_true,carries_code]
        intro e
        exact plain (by simp [raw,e])
      split at join
      · obtain ⟨_,_,join⟩ := bind_ok.mp join
        obtain ⟨_,_,join⟩ := bind_ok.mp join
        obtain ⟨u,hu,join⟩ := bind_ok.mp join
        cases join
        obtain ⟨a,b⟩ := ih h y m
        refine ⟨later a rfl,fun t e => (b t e).elim (fun a => .inl (later a rfl)) fun e => ?_⟩
        cases e
        exact .inl ⟨r,List.mem_cons_self,plain,hu⟩
      · obtain ⟨_,_,join⟩ := bind_ok.mp join
        obtain ⟨u,hu,join⟩ := bind_ok.mp join
        cases join
        obtain ⟨tail,run,h⟩ := bind_ok.mp h
        cases h
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨⟨r,List.mem_cons_self,plain,hu⟩,fun t e => .inr e⟩
        · obtain ⟨a,b⟩ := ih run y m
          exact ⟨later a rfl,fun t e => (b t e).elim (fun a => .inl (later a rfl)) fun e => by cases e⟩

/-- A weak definition. -/
def _root_.MachoLink.Read.Row.weak (y : Row) : Bool := y.kind == 0xe && y.desc &&& 0x80 != 0

/-- What atom `n` of an object refers to: another atom of it, or a name. `literals n m` says that an offset from a symbol leads from `n` to the literal `m`. -/
inductive Refers (q : Parts) (literals : Nat → Nat → Prop) (n : Nat) : Nat ⊕ String → Prop
  | part {rs r m} (records : q.held.records[n]? = some rs) (mem : r ∈ rs) (whole : carries q.held.arch r = false) (plain : r.external = false)
      (is : m+1 = r.number) (known : m < q.held.sections.length) : Refers q literals n (.inl m)
  /-- The atom of a symbol. A weak one that others can see goes by its name. -/
  | own {rs r y m} (records : q.held.records[n]? = some rs) (mem : r ∈ rs) (whole : carries q.held.arch r = false) (symbolic : r.external = true)
      (row : q.held.rows[r.number]? = some y) (inside : y.kind = 0xe) (alone : ¬(y.external = true ∧ y.weak = true)) (home : q.home[r.number]? = some m)
      (known : m < q.held.sections.length) : Refers q literals n (.inl m)
  | literal {m} (leads : literals n m) : Refers q literals n (.inl m)
  | name {rs r y} (records : q.held.records[n]? = some rs) (mem : r ∈ rs) (whole : carries q.held.arch r = false) (symbolic : r.external = true)
      (row : q.held.rows[r.number]? = some y) (others : y.external = true) : Refers q literals n (.inr y.name)

/-! ## The walk -/

/-- **What the walk goes by, and what it marks.** Objects and atoms go by their numbers. -/
structure Walked where
  /-- What Bald has of an object after cutting it. -/
  parts : Nat → Option Parts
  /-- By object: the literals that offsets from symbols lead to. -/
  literals : Nat → Nat → Nat → Prop
  live : Nat → Nat → Prop
  /-- Something live refers to the name, or the command asks for it. -/
  uses : String → Prop
  /-- The atom with the definition of a name. -/
  leads : String → Option (Nat × Nat)

/-- Bald goes by the references of a frame or an unwind record through the function that it is about. -/
def Parts.ordinary (q : Parts) (n : Nat) : Prop := ∀ s, q.held.sections[n]? = some s → s.name ≠ "__eh_frame" ∧ s.name ≠ "__compact_unwind"

def Walked.Marked (w : Walked) (o : Nat) : Nat ⊕ String → Prop
  | .inl m => w.live o m
  | .inr s => w.uses s

/-- **What the walk makes true.** -/
structure Walked.Closed (w : Walked) : Prop where
  fields : ∀ o q n, w.parts o = some q → w.live o n → q.ordinary n → ∀ e, Refers q (w.literals o) n e → w.Marked o e
  names : ∀ s r, w.uses s → w.leads s = some r → w.live r.1 r.2
  /-- S_ATTR_LIVE_SUPPORT: such an atom stays if something that it refers to does. -/
  supports : ∀ o q n s, w.parts o = some q → q.held.sections[n]? = some s → s.flags &&& 0x8000000 ≠ 0 → q.ordinary n →
    ∀ e, Refers q (w.literals o) n e → w.Marked o e ∨ (∃ s r, e = .inr s ∧ w.leads s = some r ∧ w.live r.1 r.2) → w.live o n

/-! ## What the objects are -/

/-- **How Bald's object stands for a file of the link.** `CutFrom`, `piece_fixups` and `Selected.Fits.rows` give this. Frames are left out, since the Lean
linker gives them relocations of its own. So is what has no pieces: by then Bald has put `__objc_imageinfo` of all objects into one. -/
structure Parts.Reads (q : Parts) (f : ObjectFile) : Prop where
  follow : ∀ (k : Nat) (s : Section), f.sections[k]? = some s → s.dropped = false → isInfo s = false → ∃ ps, q.pieces[k]? = some ps ∧ ps ≠ [] ∧ Follow s.size 0 ps
  known : ∀ (k : Nat) (ps : List Piece), q.pieces[k]? = some ps → ∀ p ∈ ps, p.2.2 < q.held.sections.length
  coarse : ∀ (atoms : Array (Array Atom)) (k : Nat) (as : Array Atom) (ps : List Piece), f.divide = .ok atoms → atoms[k]? = some as → q.pieces[k]? = some ps → Coarse as ps
  /-- A section without bytes is never cut. -/
  empty : ∀ (k : Nat) (s : Section) (ps : List Piece), f.sections[k]? = some s → q.pieces[k]? = some ps → s.size = 0 → ps.length ≤ 1
  /-- The section of a piece is that of the file. -/
  named : ∀ (k : Nat) (s : Section) (ps : List Piece), f.sections[k]? = some s → s.dropped = false → isInfo s = false → q.pieces[k]? = some ps → ∀ p ∈ ps,
    ∃ t, q.held.sections[p.2.2]? = some t ∧ t.name = s.name ∧ t.flags = s.flags
  fixups : ∀ (k : Nat) (s : Section) (ps : List Piece), f.sections[k]? = some s → s.dropped = false → isInfo s = false → isFrames s = false → q.pieces[k]? = some ps →
    ∀ p ∈ ps, ∃ rs fs, q.held.records[p.2.2]? = some rs ∧ joined q.held.arch q.held.target none (rs.map raw) = .ok fs ∧
      Pairs (SameFixup f s q.pieces p.1) fs (s.fixups.toList.filter fun y => p.1 ≤ y.offset && y.offset < p.2.1)
  /-- A symbol that a record can name has the row's name and place. Others see all tentative storage and aliases. -/
  rows : ∀ r i, q.held.number r = some i → ∃ y s, q.held.rows[r]? = some y ∧ f.symbols[i]? = some s ∧ y.name = s.name ∧ y.external = s.external ∧
    (∀ t, s.location = .alias t → s.external = true) ∧ (∀ size align, s.location = .common size align → s.external = true) ∧
    ∀ k, s.location = .inside k → y.kind = 0xe ∧ ∃ t ps m, f.sections[k]? = some t ∧ q.pieces[k]? = some ps ∧ q.home[r]? = some m ∧ Around ps (s.value-t.address) m
  /-- No record leads to an empty piece. -/
  firm : ∀ n m, Refers q (fun _ _ => False) n (.inl m) → ∀ (k : Nat) (ps : List Piece), q.pieces[k]? = some ps → ∀ a b, (a,b,m) ∈ ps → Firm ps (a,b,m)

/-- Atom `n` of Bald has the piece. -/
def Walked.Has (w : Walked) (x : Selected) (p : MachoLink.Piece) (o n : Nat) : Prop :=
  ∃ f q ps a b, p.file = some f ∧ x.object f = some o ∧ w.parts o = some q ∧ q.pieces[p.section_]? = some ps ∧ (a,b,n) ∈ ps ∧ a ≤ p.start ∧ p.start+p.size ≤ b

private theorem mapped {α β : Type} {as : Array α} {f : Nat → α → Result β} {bs : Array β} (ok : as.mapIdxM f = .ok bs) {k : Nat} {a : α} (at_ : as[k]? = some a) :
    ∃ b, bs[k]? = some b ∧ f k a = .ok b := by
  -- Entries before `j` are done, and `i` are left.
  have go : ∀ (i j : Nat) (inv : i + j = as.size) (ds bs : Array β), ds.size = j → Array.mapFinIdxM.map as (fun i a _ => f i a) i j inv ds = .ok bs →
      (∀ (k : Nat) b, ds[k]? = some b → bs[k]? = some b) ∧ ∀ (k : Nat) a, j ≤ k → as[k]? = some a → ∃ b, bs[k]? = some b ∧ f k a = .ok b := by
    intro i
    induction i with
    | zero =>
      intro j inv ds bs size ok
      unfold Array.mapFinIdxM.map at ok
      cases ok
      exact ⟨fun _ _ h => h,fun k a ge h => by have := (Array.getElem?_eq_some_iff.mp h).1; omega⟩
    | succ i ih =>
      intro j inv ds bs size ok
      unfold Array.mapFinIdxM.map at ok
      obtain ⟨d,run,ok⟩ := bind_ok.mp ok
      obtain ⟨old,new⟩ := ih (j+1) (by omega) _ bs (by simp [size]) ok
      have keep : ∀ (k : Nat) b, ds[k]? = some b → (ds.push d)[k]? = some b := fun k b h => by
        obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
        rw [Array.getElem?_push_lt lt,← h,Array.getElem?_eq_getElem lt]
      refine ⟨fun k b h => old k b (keep k b h),fun k a ge h => ?_⟩
      rcases Nat.eq_or_lt_of_le ge with rfl | lt
      · obtain ⟨_,rfl⟩ := Array.getElem?_eq_some_iff.mp h
        exact ⟨d,old _ _ (by rw [← size]; simp),run⟩
      · exact new k a lt h
  exact (go as.size 0 (Nat.add_zero _) #[] bs rfl ok).2 k a (Nat.zero_le _) at_

/-- The atoms of a section cover it. -/
theorem atoms_divided {f : ObjectFile} {atoms : Array (Array Atom)} (ok : f.divide = .ok atoms) {k : Nat} {s : Section} (at_ : f.sections[k]? = some s) :
    ∃ as, atoms[k]? = some as ∧ Tiles s.size 0 (as.toList.map fun a => (a.start,a.size)) := by
  have ok := label_ok ok
  obtain ⟨rows,_,ok⟩ := bind_ok.mp ok
  obtain ⟨as,there,run⟩ := mapped ok at_
  exact ⟨as,there,divide_tiles (label_ok run)⟩

/-- What `locate` finds. -/
theorem located_atom {r : Resolved} {x : Pieces} (lists : Pieces.Lists r r.files.size x) {f k v t off : Nat} (h : x.locate r f k v = some (t,off)) :
    ∃ (g : ObjectFile) (s : Section) (atoms : Array (Array Atom)) (as : Array Atom) (j : Nat) (a : Atom), r.files[f]? = some g ∧ g.sections[k]? = some s ∧
      g.divide = .ok atoms ∧ atoms[k]? = some as ∧ Tiles s.size 0 (as.toList.map fun a => (a.start,a.size)) ∧ atomAt as (v-s.address) = some j ∧
      as[j]? = some a ∧ s.address ≤ v ∧ x.all[t]? = some (.ofAtom f k s a) ∧ Loaded r.made f s := by
  unfold Pieces.locate at h
  obtain ⟨g,hg,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨first,hf,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
  rename_i low
  obtain ⟨atoms,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨as,has,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,hj,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,haj,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨atoms',ok,same⟩ := lists.atoms f g (Array.getElem?_eq_some_iff.mp hg).1 hg
  cases ha.symm.trans same
  obtain ⟨as',there,tiles⟩ := atoms_divided ok hs
  cases has.symm.trans there
  refine ⟨g,s,atoms,as,j,a,hg,hs,ok,has,tiles,hj,haj,Nat.le_of_not_lt low,?_,lists.loaded f k m g s hg hs (by rw [hf]; exact hm)⟩
  refine lists.each f k m g s atoms hg hs ha (by rw [hf]; exact hm) j a ?_
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,has]
  exact haj

/-- The fixups of an atom are those of its section that lie in it, counted from its start. -/
theorem shared_out {f : ObjectFile} {atoms : Array (Array Atom)} (ok : f.divide = .ok atoms) {k j : Nat} {s : Section} {as : Array Atom} {a : Atom}
    (at_ : f.sections[k]? = some s) (here : atoms[k]? = some as) (is : as[j]? = some a) : ∀ y ∈ a.fixups.toList,
    ({ y with offset := a.start+y.offset } : Fixup) ∈ s.fixups.toList ∧ y.offset+y.kind.width ≤ a.size := by
  have ok := label_ok ok
  obtain ⟨rows,_,ok⟩ := bind_ok.mp ok
  obtain ⟨as',there,run⟩ := mapped ok at_
  cases here.symm.trans there
  have run := label_ok run
  unfold Read.divide at run
  obtain ⟨cuts,_,run⟩ := bind_ok.mp run
  obtain ⟨fixups,share,run⟩ := bind_ok.mp run
  cases run
  rw [Array.getElem?_mapIdx] at is
  obtain ⟨part,hp,rfl⟩ := Option.map_eq_some_iff.mp is
  unfold shareFixups at share
  rw [← Array.foldlM_toList] at share
  -- What each list has so far.
  have all : ∀ (xs : List Fixup) (out d : Array (Array Fixup)), xs.foldlM (fun out x => do
        let k := lastBefore ((pieces s.size 0 cuts).toArray[·]!.1) (pieces s.size 0 cuts).toArray.size x.offset
        let (start,size) := (pieces s.size 0 cuts).toArray[k]!
        require (start ≤ x.offset && x.offset+x.kind.width ≤ start+size) s!"relocated field at {x.offset} crosses atoms"
        return out.modify k (·.push { x with offset := x.offset-start })) out = .ok d → (∀ x ∈ xs, x ∈ s.fixups.toList) →
      (∀ y ∈ (out[j]!).toList, ({ y with offset := part.1+y.offset } : Fixup) ∈ s.fixups.toList ∧ y.offset+y.kind.width ≤ part.2) →
      ∀ y ∈ (d[j]!).toList, ({ y with offset := part.1+y.offset } : Fixup) ∈ s.fixups.toList ∧ y.offset+y.kind.width ≤ part.2 := by
    intro xs
    induction xs with
    | nil => intro out d run _ h; cases run; exact h
    | cons x xs ih =>
      intro out d run mem h
      rw [List.foldlM_cons] at run
      obtain ⟨out1,step,run⟩ := bind_ok.mp run
      dsimp only at step
      obtain ⟨_,test,step⟩ := bind_ok.mp step
      cases step
      have test := require_ok.mp test
      simp only [Bool.and_eq_true,decide_eq_true_eq] at test
      refine ih _ d run (fun z hz => mem z (List.mem_cons_of_mem _ hz)) fun y hy => ?_
      rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_modify] at hy
      split at hy
      · rename_i same
        rw [same,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hp] at test hy
        simp only [Option.getD_some] at test hy
        cases old : out[j]? with
        | none => rw [old] at hy; change y ∈ ([] : List Fixup) at hy; cases hy
        | some l =>
          simp only [old,Option.map_some,Option.getD_some,Array.toList_push,List.mem_append,List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact h y (by rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,old]; exact hy)
          · refine ⟨?_,by dsimp only; omega⟩
            have : part.1+(x.offset-part.1) = x.offset := by omega
            simp only [this]
            exact mem x List.mem_cons_self
      · exact h y (by rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]; exact hy)
  exact all _ _ _ share (fun _ h => h) (by
    intro y hy
    rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_replicate] at hy
    split at hy <;> (change y ∈ ([] : List Fixup) at hy; cases hy))

private theorem field_part {b : ByteArray} {a n o w : Nat} (inside : o+w ≤ n) (size : a+n ≤ b.size) :
    CoreLink.field (b.extract a (a+n)) o w = CoreLink.field b (a+o) w := by
  have whole : (b.extract a (a+n)).size = n := by simp [ByteArray.size_extract]; omega
  unfold CoreLink.field
  rw [whole,ite_eq_left inside,ite_eq_left (by omega)]
  congr 1
  unfold Relr.Elf.number Relr.Store.read
  apply congrArg _
  apply List.map_congr_left
  intro i m
  have lt := List.mem_range.mp m
  have get (c : ByteArray) (j : Nat) : Relr.Elf.bytes c j = (c.data[j]?.map (·.toNat)).getD 0 := by
    by_cases h : j < c.size
    · rw [Array.getElem?_eq_getElem (show j < c.data.size from h)]
      simp [Relr.Elf.bytes,h,ByteArray.get]
    · rw [Array.getElem?_eq_none (show c.data.size ≤ j from Nat.le_of_not_lt h)]
      simp [Relr.Elf.bytes,h]
  rw [get,get,ByteArray.data_extract,Array.getElem?_extract,Nat.add_assoc]
  have : b.data.size = b.size := rfl
  rw [ite_eq_left (by omega)]

/-- A symbol whose offset leads to another string than its own. -/
def Crosses (r : Resolved) (x : Pieces) (f behind : Nat) (e : Target × Int) (t : Nat) : Prop :=
  ∃ i, e.1 = .symbol i ∧ (x.apart r f i behind e.2).map (·.1) = some t

private theorem single_around {size : Nat} {ps : List Piece} {n off : Nat} (follow : Follow size 0 ps) (one : ∃ a b, ps = [(a,b,n)]) : Around ps off n := by
  obtain ⟨a,b,rfl⟩ := one
  exact ⟨a,b,List.mem_singleton_self _,by rw [follow.1]; exact Nat.zero_le _,.inr rfl⟩

theorem partner {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : Pairs R as bs) : ∀ b ∈ bs, ∃ a ∈ as, R a b := by
  induction h with
  | nil => intro b m; cases m
  | cons here _ ih =>
    intro b m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,here⟩
    · obtain ⟨a,ma,h⟩ := ih b m
      exact ⟨a,List.mem_cons_of_mem _ ma,h⟩

/-- An end is the target or the subtrahend. -/
theorem ends_from {f : ObjectFile} {y : Fixup} {source stored : Nat} {e : Target × Int} (h : e ∈ ends f y source stored) :
    e.1 = y.target ∨ y.kind.minus = some e.1 := by
  unfold ends at h
  dsimp only at h
  split at h
  · split at h
    · rename_i eq _; cases List.mem_singleton.mp h; exact .inl eq.symm
    · cases List.mem_singleton.mp h; exact .inl rfl
  · rename_i eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact .inl rfl
    · exact .inr eq
  · rename_i eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact .inl rfl
    · exact .inr eq

/-- **What a field of a piece leads to, the records of Bald's atom name.** -/
theorem points {r : Resolved} {x : Pieces} {sel : Selected} {w : Walked} (lists : Pieces.Lists r r.files.size x) {f o n i t behind : Nat} {off : Int} {g : ObjectFile} {q : Parts}
    {p : MachoLink.Piece} {L : Nat → Nat → Prop} (file : r.files[f]? = some g) (well : g.WellFormed) (wide : ∀ s ∈ g.sections, ∀ y ∈ s.fixups, 0 < y.kind.width)
    (reads : q.Reads g) (at_ : x.all[i]? = some p) (own : p.file = some f) (has : w.Has sel p o n) (object : sel.object f = some o) (parts : w.parts o = some q)
    (kept : ∀ s, g.sections[p.section_]? = some s → s.dropped = false ∧ isInfo s = false ∧ isFrames s = false) (given : r.made ≠ some f)
    (aliases : ∀ (i : Nat) (s : Symbol) t, g.symbols[i]? = some s → s.location = .alias t → r.named t = r.named s.name) {y : Fixup} (mem : y ∈ p.fixups.toList) {e : Target × Int}
    (end_ : e ∈ ends g y (p.address+y.offset) ((CoreLink.field p.data y.offset y.kind.width).toOption.getD 0)) (to : x.reach r f behind e = some (t,off)) :
    (∃ m p', Refers q L n (.inl m) ∧ x.all[t]? = some p' ∧ w.Has sel p' o m) ∨
      (∃ name, Refers q L n (.inr name) ∧ (x.of r (r.home (r.named name))).map (·.1) = some t) ∨ Crosses r x f behind e t := by
  obtain ⟨k,m0,j,g',s,atoms,a,lt,file',hs,ha,hf,hj,rfl,rfl⟩ := lists.only i p f at_ own
  cases own
  cases file.symm.trans file'
  obtain ⟨atoms',ok,same⟩ := lists.atoms f g lt file
  cases ha.symm.trans same
  obtain ⟨as,has_,tiles⟩ := atoms_divided ok hs
  have hj : as[j]? = some a := by
    rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,has_] at hj
    exact hj
  obtain ⟨plain,info,frames⟩ := kept s hs
  -- The same fixup in the section.
  obtain ⟨memS,fits⟩ := shared_out ok hs has_ hj y mem
  have positive : 0 < y.kind.width := wide s (Array.mem_of_getElem? hs) { y with offset := a.start+y.offset } (Array.mem_toList_iff.mp memS)
  obtain ⟨_,size,inside⟩ := well.sections s (Array.mem_of_getElem? hs)
  have within := (inside _ (Array.mem_toList_iff.mp memS)).1
  dsimp only at within
  have filled : zeroFilled s.flags = false := by
    rw [← Bool.not_eq_true]; intro z; rw [ite_eq_left z] at size; omega
  rw [filled,ite_eq_right (by simp)] at size
  have ends_ := (tiles_end tiles (i := j) (x := (a.start,a.size)) (by rw [List.getElem?_map,Array.getElem?_toList,hj]; rfl)).1
  dsimp only at ends_
  -- Bald's atom has it as well.
  obtain ⟨f',q',ps,a0,b0,hf',ho,hq',hps,memP,low,high⟩ := has
  cases hf'
  cases parts.symm.trans hq'
  dsimp only [Piece.ofAtom] at hps low high end_
  obtain ⟨rs,fs,hrs,join,pairs⟩ := reads.fixups k s ps hs plain info frames hps _ memP
  obtain ⟨fx,memF,twin⟩ := partner pairs { y with offset := a.start+y.offset } (List.mem_filter.mpr ⟨memS,by simp; omega⟩)
  obtain ⟨from1,from2⟩ := joined_from join fx memF
  have data : (if zeroFilled s.flags = true then ByteArray.empty else s.data.extract a.start (a.start+a.size)) = s.data.extract a.start (a.start+a.size) := by simp [filled]
  rw [data,field_part fits (by omega),Nat.add_assoc] at end_
  obtain ⟨u1,W,source,sameU,wanted⟩ : ∃ (u1 : Target) (W : Int → Prop), (∃ r ∈ rs, carries q.held.arch r = false ∧ q.held.target (raw r) = .ok u1) ∧ Same g q.pieces W u1 e.1 ∧
      ∀ j, e.1 = .section_ j → W e.2 := by
    rcases ends_from end_ with is | is
    · refine ⟨fx.target,fun v => ∃ j, y.target = .section_ j ∧ (y.target,v) ∈ ends g y (s.address+(a.start+y.offset)) ((CoreLink.field s.data (a.start+y.offset) y.kind.width).toOption.getD 0),
        from1,by rw [is]; exact twin.target,fun j eq => ⟨j,is.symm.trans eq,?_⟩⟩
      have : (y.target,e.2) = e := by rw [← is]
      rw [this]
      exact end_
    · have twin := twin.minus
      dsimp only at twin
      rw [is] at twin
      cases eq : fx.kind.minus with
      | none => rw [eq] at twin; exact twin.elim
      | some u1 =>
        rw [eq] at twin
        exact ⟨u1,_,(from2 u1 eq).resolve_right (by simp),twin,fun _ _ => trivial⟩
  obtain ⟨rec,memR,whole,named⟩ := source
  -- A piece of this file at the address that Bald's atom `m` has.
  have reach_own : ∀ {j v m off : Nat} {ps'}, x.locate r f j v = some (t,off) → q.pieces[j]? = some ps' → (∀ a b, (a,b,m) ∈ ps' → Firm ps' (a,b,m)) →
      (∀ s', g.sections[j]? = some s' → s'.address ≤ v → v ≤ s'.address+s'.size → Around ps' (v-s'.address) m) → ∃ p', x.all[t]? = some p' ∧ w.Has sel p' o m := by
    intro j v m off ps' found hps' firm around
    obtain ⟨g2,s2,at2,as2,j2,a2,hg2,hs2,ok2,has2,tiles2,hat,ha2,low2,all2,plain2,info2⟩ := located_atom lists found
    cases file.symm.trans hg2
    cases ok.symm.trans ok2
    obtain ⟨a3,ha3,start3,end3⟩ := atom_around tiles2 hat
    have bound := (tiles_end tiles2 (i := j2) (x := (a3.start,a3.size)) (by rw [List.getElem?_map,Array.getElem?_toList,ha3]; rfl)).1
    dsimp only at bound
    have info2 : isInfo s2 = false := by rw [← Bool.not_eq_true]; exact fun h => given (info2 h)
    obtain ⟨ps3,hps3,_,follow⟩ := reads.follow j s2 hs2 plain2 info2
    cases hps'.symm.trans hps3
    obtain ⟨a6,b6,mem6,le6,in6⟩ := around s2 hs2 low2 (by omega)
    obtain ⟨a5,b5,mem5,low5,high5⟩ := around_whole tiles2 follow (reads.coarse _ j as2 ps' ok has2 hps') ha3 start3 end3 ⟨a6,b6,mem6,le6,in6,firm _ _ mem6⟩
    cases ha2.symm.trans ha3
    exact ⟨_,all2,f,q,ps',a5,b5,rfl,object,parts,hps',mem5,low5,high5⟩
  rcases target_cases named with ⟨symbolic,i,hrow,rfl⟩ | ⟨symbolic,low',high',rfl⟩
  · -- The record names a symbol.
    obtain ⟨u,addend⟩ := e
    cases u with
    | section_ => exact sameU.elim
    | symbol i' =>
    cases sameU
    have number : q.held.number rec.number = some i := by unfold Held.number; rw [← List.getElem?_toArray,hrow]; rfl
    obtain ⟨z,y1,hz,hy1,name,visible,alias_,common_,home⟩ := reads.rows _ _ number
    have ref : r.referent f i = if y1.external then r.named y1.name else .own f i := by
      unfold Resolved.referent
      rw [file,Option.bind_some,hy1]
      cases loc : y1.location with
      | alias t => simp only [loc]; rw [alias_ t loc,ite_eq_left rfl]; exact aliases i y1 t hy1 loc
      | _ => simp [loc]
    unfold Pieces.reach at to
    dsimp only at to
    split at to
    · rename_i z crossed
      cases to
      exact .inr (.inr ⟨i,rfl,by rw [crossed]; rfl⟩)
    obtain ⟨⟨t',off'⟩,found,same⟩ := Option.map_eq_some_iff.mp to
    cases same
    clear to
    cases ext : y1.external with
    | true =>
      rw [ext,ite_eq_left rfl] at ref
      have refers : Refers q L n (.inr y1.name) := name ▸ .name hrs memR whole symbolic hz (visible.trans ext)
      rw [ref] at found
      exact .inr (.inl ⟨_,refers,by rw [found]; rfl⟩)
    | false =>
      rw [ext,ite_eq_right (by simp)] at ref
      have at_home : r.home (.own f i) = Resolved.symbolHome f y1 := by unfold Resolved.home; dsimp only; rw [file,Option.bind_some,hy1]
      rw [ref,at_home] at found
      cases loc : y1.location with
      | alias t => rw [alias_ t loc] at ext; cases ext
      | common size align => rw [common_ size align loc] at ext; cases ext
      | undefined => simp only [Resolved.symbolHome,loc] at found; cases found
      | absolute => simp only [Resolved.symbolHome,loc] at found; cases found
      | inside k' =>
        obtain ⟨kind,s2,ps2,m,hs2,hps2,hm,around⟩ := home k' loc
        simp only [Resolved.symbolHome,loc] at found
        obtain ⟨_,_,mem',_⟩ := id around
        have refers : ∀ L, Refers q L n (.inl m) := fun _ => .own hrs memR whole symbolic hz kind (by rw [visible,ext]; simp) hm (reads.known k' ps2 hps2 _ mem')
        obtain ⟨p',hp',has'⟩ := reach_own (show x.locate r f k' y1.value = some (t',off') from found) hps2 (reads.firm n m (refers _) k' ps2 hps2)
          (fun s' hs' _ _ => by cases hs2.symm.trans hs'; exact around)
        exact .inl ⟨m,p',refers _,hp',has'⟩
  · -- It names a section.
    obtain ⟨u,v⟩ := e
    cases u with
    | symbol => exact sameU.elim
    | section_ j' =>
    obtain ⟨ps',hps',either⟩ := sameU
    unfold Pieces.reach at to
    dsimp only at to
    split at to
    · cases to
    rename_i positive_
    obtain ⟨⟨t',off'⟩,found,same⟩ := Option.map_eq_some_iff.mp to
    cases same
    clear to
    have refers : ∀ L, Refers q L n (.inl (rec.number-1)) := fun _ => .part hrs memR whole symbolic (by omega) (by omega)
    obtain ⟨p',hp',has'⟩ := reach_own (m := rec.number-1) found hps' (reads.firm n _ (refers _) j' ps' hps') (fun s' hs' low' up' => by
      rcases either with one | around
      · obtain ⟨g2,s2,_,_,_,_,hg2,hs2,_,_,_,_,_,_,_,plain2,info2⟩ := located_atom lists found
        cases file.symm.trans hg2
        cases hs'.symm.trans hs2
        obtain ⟨ps3,hps3,_,follow⟩ := reads.follow j' s' hs' plain2 (by rw [← Bool.not_eq_true]; exact fun h => given (info2 h))
        cases hps'.symm.trans hps3
        exact single_around follow one
      · have := around v s' (wanted j' rfl) hs' (by omega) (by omega)
        rwa [show (v-(s'.address : Int)).toNat = v.toNat-s'.address by omega] at this)
    exact .inl ⟨rec.number-1,p',refers _,hp',has'⟩

/-! ## The stage -/

open Meaning

/-- What a program needs, by the rules of the stage. -/
inductive Needs (l : Link) : Nat → Prop
  | asked {i} (mem : i ∈ l.job.asked l.pieces) : Needs l i
  | root {i} (lt : i < l.pieces.all.size) (root : l.root l.pieces.all[i]! = true) : Needs l i
  | field {i file q t} (needed : Needs l i) (own : l.pieces.all[i]!.file = some file) (mem : q ∈ l.pieces.all[i]!.fixups.toList)
      (to : t ∈ l.leadsTo l.pieces.all[i]! file q) : Needs l t
  | unwind {f t} (mem : f ∈ l.pieces.functions) (long : f.length ≠ 0) (needed : Needs l f.piece) (to : t ∈ l.handlers f) : Needs l t
  | support {i} (lt : i < l.pieces.all.size) (flag : l.pieces.all[i]!.flags &&& 0x8000000 ≠ 0) (plain : l.pieces.all[i]!.isFrame = false)
      (own : l.job.lost l.pieces.all[i]! = false) {t} (to : t ∈ l.job.targets l.pieces l.pieces.all[i]!) (needed : Needs l t) : Needs l i

variable {l : Link} {x : Selected} {w : Walked}

/-- `reach` finds pieces that exist. -/
theorem reach_exists (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces) {f behind : Nat} {e : Target × Int} {z}
    (h : l.pieces.reach l.job.resolved f behind e = some z) : z.1 < l.pieces.all.size := by
  have locate : ∀ {f k v z}, l.pieces.locate l.job.resolved f k v = some z → z.1 < l.pieces.all.size := by
    intro f k v z h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := located_atom lists (t := z.1) (off := z.2) h
    exact (Array.getElem?_eq_some_iff.mp h).1
  have of_ : ∀ {h z}, l.pieces.of l.job.resolved h = some z → z.1 < l.pieces.all.size := by
    intro h z e
    unfold Pieces.of at e
    split at e
    · exact locate e
    · obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨p,hp,_⟩ := lists.commons _ _ hi
      exact (Array.getElem?_eq_some_iff.mp hp).1
    · cases e
  have other : ∀ {f i a z}, l.pieces.other l.job.resolved f i a = some z → z.1 < l.pieces.all.size := by
    intro f i a z h
    unfold Pieces.other at h
    obtain ⟨⟨own,to⟩,string,h⟩ := Option.bind_eq_some_iff.mp h
    cases to with
    | none => cases h
    | some z' =>
    simp only [Option.bind_eq_bind,Option.bind_some] at h
    split at h
    · cases h
    have h : z' = z := Option.some.inj h
    subst h
    unfold Pieces.string at string
    obtain ⟨g,_,string⟩ := Option.bind_eq_some_iff.mp string
    obtain ⟨s,_,string⟩ := Option.bind_eq_some_iff.mp string
    split at string
    · obtain ⟨u,_,string⟩ := Option.bind_eq_some_iff.mp string
      split at string
      · cases string
      dsimp only [Option.pure_def,Option.bind_eq_bind,Option.bind_some] at string
      obtain ⟨b,at_,string⟩ := Option.bind_eq_some_iff.mp string
      split at string
      · cases string; have low := locate at_; exact low
      · simp only [Option.some.injEq,Prod.mk.injEq] at string
        obtain ⟨_,string⟩ := string
        split at string
        · cases string
        · exact locate string
    · cases string
  unfold Pieces.reach at h
  split at h
  · split at h
    · cases h
    · obtain ⟨_,found,rfl⟩ := Option.map_eq_some_iff.mp h; exact locate found
  · split at h
    · rename_i apart
      cases h
      unfold Pieces.apart at apart
      split at apart
      · cases apart
      split at apart
      · rename_i found; cases apart; exact other found
      · obtain ⟨_,found,rfl⟩ := Option.map_eq_some_iff.mp apart; exact other found
    · obtain ⟨_,found,rfl⟩ := Option.map_eq_some_iff.mp h; exact of_ found

theorem of_exists' (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces) {h : Home} {z} (e : l.pieces.of l.job.resolved h = some z) :
    z.1 < l.pieces.all.size := by
  unfold Pieces.of at e
  split at e
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := located_atom lists (t := z.1) (off := z.2) e
    exact (Array.getElem?_eq_some_iff.mp h).1
  · obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨p,hp,_⟩ := lists.commons _ _ hi
    exact (Array.getElem?_eq_some_iff.mp hp).1
  · cases e

theorem needs_exists (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces) (lsda : ∀ f ∈ l.pieces.functions, ∀ z ∈ f.lsda, z.1 < l.pieces.all.size)
    {i : Nat} (h : Needs l i) : i < l.pieces.all.size := by
  cases h with
  | asked mem =>
    unfold Job.asked at mem
    obtain ⟨name,_,h⟩ := List.mem_filterMap.mp mem
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
    exact of_exists' lists hz
  | root lt => exact lt
  | field _ _ _ to =>
    obtain ⟨e,_,h⟩ := List.mem_filterMap.mp to
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
    exact reach_exists lists hz
  | unwind mem _ _ to =>
    rcases List.mem_append.mp to with to | to
    · obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp to)
      exact lsda _ mem z hz
    · obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp to)
      obtain ⟨_,_,hz⟩ := Option.bind_eq_some_iff.mp hz
      exact of_exists' lists hz
  | support lt => exact lt

/-- What a program needs meets the stage. The exception table of a function is a piece as well (`lsda`). -/
theorem needs_keeps (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces)
    (lsda : ∀ f ∈ l.pieces.functions, ∀ z ∈ f.lsda, z.1 < l.pieces.all.size) : l.Keeps (Needs l) where
  known _ := needs_exists lists lsda
  asked _ mem := .asked mem
  roots _ lt h := .root lt h
  fields _ h _ own _ mem _ to := .field h own mem to
  unwinds _ mem long h _ to := .unwind mem long h to
  supports _ lt flag plain own _ to h := .support lt flag plain own to h

/-- What is reached from a piece through files that only the Lean linker has: selector stubs, and what they use. -/
inductive Through (l : Link) (x : Selected) : Nat → Nat → Prop
  | here {i} : Through l x i i
  | made {i f q t j} (own : l.pieces.all[i]!.file = some f) (none_ : x.object f = none) (mem : q ∈ l.pieces.all[i]!.fixups.toList)
      (to : t ∈ l.leadsTo l.pieces.all[i]! f q) (more : Through l x t j) : Through l x i j

/-- **Bald keeps the piece**: its atom is live, or for tentative storage something refers to the name. -/
def Walked.Keeps (w : Walked) (l : Link) (x : Selected) (i : Nat) : Prop :=
  match l.pieces.all[i]!.file with
  | none => ∃ name, l.pieces.commons[name]? = some i ∧ w.uses name
  | some f => match x.object f with
    | some o => ∃ n, w.Has x l.pieces.all[i]! o n ∧ w.live o n
    | none => True

/-- Something refers to the name. -/
def Walked.Mentions (w : Walked) (name : String) : Prop := w.uses name ∨ ∃ o q n, w.parts o = some q ∧ Refers q (w.literals o) n (.inr name)

/-- S_ATTR_LIVE_SUPPORT. -/
def supporting (p : MachoLink.Piece) : Prop := p.flags &&& 0x8000000 ≠ 0

/-- **The names of the walk are those of the link**, and what else the walk takes as given. -/
structure Walked.Agrees (w : Walked) (l : Link) (x : Selected) : Prop where
  /-- The definition of a name in an object is the atom that the walk goes to. -/
  leads : ∀ name f k a o, w.Mentions name → l.job.resolved.home (l.job.resolved.named name) = .inside f k a → x.object f = some o → ∃ m, w.leads name = some (o,m) ∧
    ∀ g q s ps, l.job.resolved.files[f]? = some g → w.parts o = some q → g.sections[k]? = some s → q.pieces[k]? = some ps → Holds ps (a-s.address) m
  /-- An alias of tentative storage uses its name. -/
  common : ∀ name c, w.uses name → l.job.resolved.home (l.job.resolved.named name) = .common c → w.uses c
  /-- A selector stub leads to what it calls. -/
  made : ∀ name f k a t off, w.uses name → l.job.resolved.home (l.job.resolved.named name) = .inside f k a → x.object f = none →
    l.pieces.locate l.job.resolved f k a = some (t,off) → ∀ j, Through l x t j → w.Keeps l x j
  /-- An offset from the name of a string leads to another only within its object, and the walk knows. -/
  crosses : ∀ (i : Nat) p f o n t e y, l.pieces.all[i]? = some p → p.file = some f → x.object f = some o → w.Has x p o n → w.live o n ∨ supporting p → y ∈ p.fixups.toList →
    e ∈ ends l.job.resolved.files[f]! y (p.address+y.offset) ((CoreLink.field p.data y.offset y.kind.width).toOption.getD 0) →
    Crosses l.job.resolved l.pieces f (p.behind l.job.resolved.files[f]! y) e t → ∃ m p', w.literals o n m ∧ l.pieces.all[t]? = some p' ∧ w.Has x p' o m

/-- What is asked of the files of a link. -/
structure Walked.Reads (w : Walked) (l : Link) (x : Selected) : Prop where
  files : ∀ f o g, x.object f = some o → l.job.resolved.files[f]? = some g → ∃ q, w.parts o = some q ∧ q.Reads g
  /-- Bald has no object for the file that the Lean linker makes. -/
  own : ∀ f o, x.object f = some o → l.job.resolved.made ≠ some f
  /-- An alias in an object is the definition of its name. -/
  aliases : ∀ f o g (i : Nat) (s : Symbol) t, x.object f = some o → l.job.resolved.files[f]? = some g → g.symbols[i]? = some s → s.location = .alias t →
    l.job.resolved.named t = l.job.resolved.named s.name
  sound : ∀ g ∈ l.job.resolved.files, g.WellFormed ∧ ∀ s ∈ g.sections, ∀ y ∈ s.fixups, 0 < y.kind.width
  lsda : ∀ f ∈ l.pieces.functions, ∀ z ∈ f.lsda, z.1 < l.pieces.all.size
  /-- Nothing refers to unwind records. -/
  apart : ∀ i, Needs l i → l.pieces.all[i]!.name ≠ "__eh_frame" ∧ l.pieces.all[i]!.name ≠ "__compact_unwind"

private theorem at_bang {i : Nat} {p : MachoLink.Piece} (h : l.pieces.all[i]? = some p) : l.pieces.all[i]! = p := by
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h]; rfl

private theorem bang_at {i : Nat} (lt : i < l.pieces.all.size) : l.pieces.all[i]? = some l.pieces.all[i]! := by
  rw [Array.getElem?_eq_getElem lt,getElem!_pos l.pieces.all _ lt]

/-- A piece in one of Bald's objects leads through no others. -/
theorem kept_here {t o m : Nat} {p : MachoLink.Piece} (at_ : l.pieces.all[t]? = some p) (has : w.Has x p o m) (live : w.live o m) :
    ∀ j, Through l x t j → w.Keeps l x j := by
  obtain ⟨f,q,ps,a,b,own,object,rest⟩ := has
  have e := at_bang at_
  intro j h
  cases h with
  | here =>
    unfold Walked.Keeps
    rw [e,own]
    dsimp only
    rw [object]
    exact ⟨m,⟨f,q,ps,a,b,own,object,rest⟩,live⟩
  | made own' none_ =>
    rw [e,own] at own'
    cases own'
    rw [object] at none_; cases none_

/-- A piece that `locate` finds is in Bald's atom around that address. -/
theorem located_has (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces) (reads : w.Reads l x) {f k a t off o m : Nat}
    (h : l.pieces.locate l.job.resolved f k a = some (t,off)) (object : x.object f = some o)
    (around : ∀ g q s ps, l.job.resolved.files[f]? = some g → w.parts o = some q → g.sections[k]? = some s → q.pieces[k]? = some ps → Holds ps (a-s.address) m) :
    ∃ p, l.pieces.all[t]? = some p ∧ w.Has x p o m := by
  obtain ⟨g,s,atoms,as,j,a',hg,hs,ok,has,tiles,hat,ha,low,all,plain,info⟩ := located_atom lists h
  obtain ⟨q,hq,read⟩ := reads.files f o g object hg
  obtain ⟨ps,hps,_,follow⟩ := read.follow k s hs plain (by rw [← Bool.not_eq_true]; exact fun h => reads.own f o object (info h))
  obtain ⟨a3,ha3,start3,end3⟩ := atom_around tiles hat
  obtain ⟨a5,b5,mem5,low5,high5⟩ := around_whole tiles follow (read.coarse _ k as ps ok has hps) ha3 start3 end3 (around g q s ps hg hq hs hps)
  cases ha.symm.trans ha3
  exact ⟨_,all,f,q,ps,a5,b5,rfl,object,hq,hps,mem5,low5,high5⟩

/-- **What a used name leads to, Bald keeps.** -/
theorem Walked.Closed.name (closed : w.Closed) (agrees : w.Agrees l x) (reads : w.Reads l x) (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces)
    {name : String} {t : Nat} (uses : w.uses name) (to : (l.pieces.of l.job.resolved (l.job.resolved.home (l.job.resolved.named name))).map (·.1) = some t) :
    ∀ j, Through l x t j → w.Keeps l x j := by
  obtain ⟨⟨t',off⟩,found,rfl⟩ := Option.map_eq_some_iff.mp to
  cases h : l.job.resolved.home (l.job.resolved.named name) with
  | inside f k a =>
    rw [h] at found
    have found : l.pieces.locate l.job.resolved f k a = some (t',off) := found
    cases object : x.object f with
    | none => exact agrees.made name f k a t' off uses h object found
    | some o =>
      obtain ⟨m,to_,around⟩ := agrees.leads name f k a o (.inl uses) h object
      obtain ⟨p,at_,has⟩ := located_has lists reads found object around
      exact kept_here at_ has (closed.names name (o,m) uses to_)
  | common c =>
    rw [h] at found
    obtain ⟨i,hi,e⟩ := Option.map_eq_some_iff.mp (show (l.pieces.commons[c]?).map (·,0) = some (t',off) from found)
    cases e
    obtain ⟨p,hp,none_⟩ := lists.commons c _ hi
    intro j through
    cases through with
    | here =>
      unfold Walked.Keeps
      rw [at_bang hp,none_]
      exact ⟨c,hi,agrees.common name c uses h⟩
    | made own => rw [at_bang hp,none_] at own; cases own
  | _ => rw [h] at found; cases found

/-- **What the fields of a piece lead to, Bald keeps**, if it keeps the piece. -/
theorem Walked.Closed.field (closed : w.Closed) (agrees : w.Agrees l x) (reads : w.Reads l x) (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces)
    {i t f : Nat} {y : Fixup} (needed : Needs l i) (kept : ∀ j, Through l x i j → w.Keeps l x j) (own : l.pieces.all[i]!.file = some f)
    (mem : y ∈ l.pieces.all[i]!.fixups.toList) (to : t ∈ l.leadsTo l.pieces.all[i]! f y) : ∀ j, Through l x t j → w.Keeps l x j := by
  cases object : x.object f with
  | none => exact fun j h => kept j (.made own object mem to h)
  | some o =>
  obtain ⟨e,end_,h⟩ := List.mem_filterMap.mp to
  obtain ⟨⟨t',off⟩,reach,rfl⟩ := Option.map_eq_some_iff.mp h
  have here := kept i .here
  unfold Walked.Keeps at here
  rw [own] at here
  dsimp only at here
  rw [object] at here
  obtain ⟨n,has,live⟩ := here
  have lt := needs_exists lists reads.lsda needed
  have at_ := bang_at lt
  obtain ⟨k,m0,j0,g,s,atoms,a,inside,file,hs,ha,hf,hj,_,is⟩ := lists.only i _ f at_ own
  obtain ⟨q,parts,read⟩ := reads.files f o g object file
  have well := reads.sound g (Array.mem_of_getElem? file)
  have file_ : l.job.resolved.files[f]! = g := by rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,file]; rfl
  rw [show l.files[f]! = g from file_] at end_
  have plain := reads.apart i needed
  have kept' : ∀ s', g.sections[l.pieces.all[i]!.section_]? = some s' → s'.dropped = false ∧ isInfo s' = false ∧ isFrames s' = false := by
    intro s' hs'
    rw [is] at hs' plain
    cases hs.symm.trans hs'
    have ⟨plain_,info⟩ := lists.loaded f k m0 g s file hs hf
    exact ⟨plain_,by rw [← Bool.not_eq_true]; exact fun h => reads.own f o object (info h),by
      unfold isFrames
      have : (s.name == "__eh_frame") = false := by simpa [Piece.ofAtom] using plain.1
      simp [this]⟩
  have ordinary : q.ordinary n := by
    obtain ⟨f',q',ps,a0,b0,hf',ho,hq',hps,memP,_⟩ := has
    rw [own] at hf'; cases hf'
    cases parts.symm.trans hq'
    rw [is] at hps plain
    intro t ht
    have ⟨plain_,info⟩ := lists.loaded f k m0 g s file hs hf
    obtain ⟨t',ht',name,_⟩ := read.named k s ps hs plain_ (by rw [← Bool.not_eq_true]; exact fun h => reads.own f o object (info h)) hps _ memP
    cases ht.symm.trans ht'
    rw [name]
    exact plain
  rcases points (L := w.literals o) lists file well.1 well.2 read at_ own has object parts kept' (reads.own f o object) (fun i s t => reads.aliases f o g i s t object file) mem end_ reach with ⟨m,p',refers,hp',has'⟩ | ⟨name,refers,to_⟩ | crosses
  · exact kept_here hp' has' (closed.fields o q n parts live ordinary _ refers)
  · exact closed.name agrees reads lists (closed.fields o q n parts live ordinary _ refers) to_
  · obtain ⟨m,p',literal,hp',has'⟩ := agrees.crosses i _ f o n t' e y at_ own object has (.inl live) mem (by rw [file_]; exact end_) crosses
    exact kept_here hp' has' (closed.fields o q n parts live ordinary _ (.literal literal))

/-- The section of a piece without bytes has none. -/
private theorem empty_piece {f : ObjectFile} {atoms : Array (Array Atom)} (ok : f.divide = .ok atoms) {k j : Nat} {s : Section} {as : Array Atom} {a : Atom}
    (at_ : f.sections[k]? = some s) (here : atoms[k]? = some as) (is : as[j]? = some a) (zero : a.size = 0) : s.size = 0 := by
  have ok := label_ok ok
  obtain ⟨rows,_,ok⟩ := bind_ok.mp ok
  obtain ⟨as',there,run⟩ := mapped ok at_
  cases here.symm.trans there
  have run := label_ok run
  unfold Read.divide at run
  obtain ⟨cuts,_,run⟩ := bind_ok.mp run
  obtain ⟨fixups,share,run⟩ := bind_ok.mp run
  cases run
  rw [Array.getElem?_mapIdx] at is
  obtain ⟨part,hp,rfl⟩ := Option.map_eq_some_iff.mp is
  have part_ : part ∈ pieces s.size 0 cuts := by simpa using Array.mem_of_getElem? hp
  have go : ∀ (cs : List Nat) (p : Nat), p < s.size → ∀ q ∈ pieces s.size p cs, 0 < q.2 := by
    intro cs
    induction cs with
    | nil => intro p lt q m; cases List.mem_singleton.mp m; dsimp only; omega
    | cons c cs ih =>
      intro p lt q m
      unfold pieces at m
      split at m
      · rename_i h
        rcases List.mem_cons.mp m with rfl | m
        · dsimp only; omega
        · exact ih c h.2 q m
      · exact ih p lt q m
  rcases Nat.eq_zero_or_pos s.size with h | h
  · exact h
  · have := go cuts 0 h part part_
    dsimp only at zero; omega

/-- Only one of Bald's atoms has a piece of the claim. -/
theorem has_one (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces) (reads : w.Reads l x) {t o o' n n' : Nat} {p : MachoLink.Piece}
    (at_ : l.pieces.all[t]? = some p) (a : w.Has x p o n) (b : w.Has x p o' n') : o = o' ∧ n = n' := by
  obtain ⟨f,q,ps,a1,b1,own,object,parts,hps,mem,low,high⟩ := a
  obtain ⟨f',q',ps',a2,b2,own',object',parts',hps',mem',low',high'⟩ := b
  rw [own] at own'; cases own'
  rw [object] at object'; cases object'
  rw [parts] at parts'; cases parts'
  rw [hps] at hps'; cases hps'
  refine ⟨rfl,?_⟩
  obtain ⟨k,m0,j0,g,s,atoms,a,inside,file,hs,ha,hf,hj,_,rfl⟩ := lists.only t p f at_ own
  obtain ⟨atoms',ok,same⟩ := lists.atoms f g inside file
  cases ha.symm.trans same
  obtain ⟨as,has_,tiles⟩ := atoms_divided ok hs
  have hj : as[j0]? = some a := by
    rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,has_] at hj
    exact hj
  obtain ⟨q'',hq'',read⟩ := reads.files f o g object file
  cases parts.symm.trans hq''
  have ⟨plain_,info⟩ := lists.loaded f k m0 g s file hs hf
  obtain ⟨ps'',hps'',_,follow⟩ := read.follow k s hs plain_ (by rw [← Bool.not_eq_true]; exact fun h => reads.own f o object (info h))
  cases (show q.pieces[k]? = some ps from hps).symm.trans hps''
  have positive : 0 < a.size ∨ s.size = 0 := by
    rcases Nat.eq_zero_or_pos a.size with h | h
    · exact .inr (empty_piece ok hs has_ hj h)
    · exact .inl h
  dsimp only [Piece.ofAtom] at low high low' high'
  -- Two entries with a byte in common are the same.
  have order : ∀ {ps : List Piece} {p : Nat}, Follow s.size p ps → ∀ a b n, (a,b,n) ∈ ps → p ≤ a ∧ a ≤ b ∧ b ≤ s.size := by
    intro ps
    induction ps with
    | nil => intro p _ a b n m; cases m
    | cons z zs ih =>
      intro p fo a b n m
      obtain ⟨za,zb,zn⟩ := z
      obtain ⟨rfl,up,rest⟩ := fo
      have top : zb ≤ s.size := by
        cases zs with
        | nil => exact Nat.le_of_eq rest
        | cons y ys =>
          obtain ⟨ya,yb,yn⟩ := y
          have := ih rest ya yb yn List.mem_cons_self
          omega
      rcases List.mem_cons.mp m with e | m
      · cases e; exact ⟨Nat.le_refl _,up,top⟩
      · have := ih rest a b n m
        omega
  have one : ∀ {ps : List Piece} {p : Nat}, Follow s.size p ps → ∀ a b n a' b' n', (a,b,n) ∈ ps → (a',b',n') ∈ ps → a < b' → a' < b → n = n' := by
    intro ps
    induction ps with
    | nil => intro p _ a b n _ _ _ m; cases m
    | cons z zs ih =>
      intro p fo a b n a' b' n' m m' lt lt'
      obtain ⟨za,zb,zn⟩ := z
      obtain ⟨rfl,_,rest⟩ := fo
      rcases List.mem_cons.mp m with e | r <;> rcases List.mem_cons.mp m' with e' | r'
      · cases e; cases e'; rfl
      · cases e; have := order rest _ _ _ r'; omega
      · cases e'; have := order rest _ _ _ r; omega
      · exact ih rest a b n a' b' n' r r' lt lt'
  rcases positive with h | h
  · exact one follow _ _ _ _ _ _ mem mem' (by omega) (by omega)
  · obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (Nat.le_antisymm (read.empty k s ps hs hps h) (List.length_pos_of_mem mem))
    cases List.mem_singleton.mp mem
    cases List.mem_singleton.mp mem'
    rfl

/-- Each piece is in one of Bald's atoms, if Bald has the file. -/
theorem has_some (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces) (reads : w.Reads l x) {t f o : Nat} {p : MachoLink.Piece}
    (at_ : l.pieces.all[t]? = some p) (own : p.file = some f) (object : x.object f = some o) : ∃ n, w.Has x p o n := by
  obtain ⟨k,m0,j0,g,s,atoms,a,inside,file,hs,ha,hf,hj,_,rfl⟩ := lists.only t p f at_ own
  obtain ⟨atoms',ok,same⟩ := lists.atoms f g inside file
  cases ha.symm.trans same
  obtain ⟨as,has_,tiles⟩ := atoms_divided ok hs
  have hj : as[j0]? = some a := by
    rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,has_] at hj
    exact hj
  obtain ⟨q,parts,read⟩ := reads.files f o g object file
  have ⟨plain_,info⟩ := lists.loaded f k m0 g s file hs hf
  obtain ⟨ps,hps,some_,follow⟩ := read.follow k s hs plain_ (by rw [← Bool.not_eq_true]; exact fun h => reads.own f o object (info h))
  have bound := (tiles_end tiles (i := j0) (x := (a.start,a.size)) (by rw [List.getElem?_map,Array.getElem?_toList,hj]; rfl)).1
  dsimp only at bound
  suffices ∃ n u v, (u,v,n) ∈ ps ∧ u ≤ a.start ∧ a.start+a.size ≤ v by
    obtain ⟨n,u,v,mem,low,high⟩ := this
    exact ⟨n,f,q,ps,u,v,rfl,object,parts,hps,mem,low,high⟩
  -- Some piece is around each offset.
  have cover : ∀ {ps : List Piece} {p off : Nat}, Follow s.size p ps → ps ≠ [] → p ≤ off → off ≤ s.size → ∃ n, Around ps off n := by
    intro ps
    induction ps with
    | nil => intro p off _ no; exact absurd rfl no
    | cons z zs ih =>
      intro p off fo _ low high
      cases zs with
      | nil => exact ⟨z.2.2,z.1,z.2.1,List.mem_cons_self,by rw [fo.1]; exact low,.inr rfl⟩
      | cons y ys =>
        rcases Nat.lt_or_ge off z.2.1 with h | h
        · exact ⟨z.2.2,z.1,z.2.1,List.mem_cons_self,by rw [fo.1]; exact low,.inl h⟩
        · obtain ⟨n,u,v,mem,low',high'⟩ := ih fo.2.2 (by simp) h high
          exact ⟨n,u,v,List.mem_cons_of_mem _ mem,low',high'.imp id fun e => by rw [List.getLast?_cons_cons]; exact e⟩
  obtain ⟨n,around⟩ := cover follow some_ (Nat.zero_le _) (show a.start ≤ s.size by omega)
  rcases Nat.eq_zero_or_pos a.size with zero | positive
  · -- Then the section is empty, and any piece will do.
    have empty := empty_piece ok hs has_ hj zero
    obtain ⟨u,v,mem,low,_⟩ := around
    exact ⟨n,u,v,mem,low,by omega⟩
  · obtain ⟨u1,v1,mem1,le1,in1⟩ := around
    have firm : u1 < v1 := in1.elim (by omega) fun last => by have := last_end follow last; dsimp only at this; omega
    obtain ⟨u,v,mem,low,high⟩ := around_whole tiles follow (read.coarse _ k as ps ok has_ hps) hj (Nat.le_refl _) (.inl (by omega)) ⟨u1,v1,mem1,le1,in1,.inl firm⟩
    exact ⟨n,u,v,mem,low,high⟩

/-- **What the walk starts with, and what an unwind record keeps**, for the pieces of the claim. -/
structure Walked.Starts (w : Walked) (l : Link) (x : Selected) : Prop where
  asked : ∀ i ∈ l.job.asked l.pieces, ∀ j, Through l x i j → w.Keeps l x j
  roots : ∀ i < l.pieces.all.size, l.root l.pieces.all[i]! = true → ∀ j, Through l x i j → w.Keeps l x j
  handlers : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → w.Keeps l x f.piece → ∀ t ∈ l.handlers f, ∀ j, Through l x t j → w.Keeps l x j

/-- Where S_ATTR_LIVE_SUPPORT is, the walk can miss a reason to stay if it is an alias of tentative storage, or a file that Bald has not. No compiler
makes such sections. -/
structure Walked.Plain (w : Walked) (l : Link) (x : Selected) : Prop where
  files : ∀ (i : Nat) p f, l.pieces.all[i]? = some p → supporting p → p.file = some f → ∃ o, x.object f = some o
  reasons : ∀ (i : Nat) p t p' f, l.pieces.all[i]? = some p → supporting p → t ∈ l.job.targets l.pieces p → l.pieces.all[t]? = some p' → p'.file = some f →
    ∃ o, x.object f = some o
  aliases : ∀ (i : Nat) p f o q n name c, l.pieces.all[i]? = some p → supporting p → p.file = some f → x.object f = some o → w.parts o = some q → w.Has x p o n →
    Refers q (w.literals o) n (.inr name) → l.job.resolved.home (l.job.resolved.named name) = .common c → w.uses c → w.uses name

/-- **Bald keeps all that a program needs.** `Keeps` holds for the least that the rules of the stage allow, and Bald's walk has marked all of it. -/
theorem Walked.Closed.stage (closed : w.Closed) (agrees : w.Agrees l x) (reads : w.Reads l x) (starts : w.Starts l x) (plain : w.Plain l x)
    (made : Pieces.make l.job.resolved = .ok l.pieces) : l.Keeps (Needs l) ∧ ∀ i, Needs l i → w.Keeps l x i := by
  have lists := Pieces.make_lists made
  refine ⟨needs_keeps lists reads.lsda,?_⟩
  suffices ∀ i, Needs l i → ∀ j, Through l x i j → w.Keeps l x j from fun i h => this i h i .here
  intro i needed
  induction needed with
  | asked mem => exact starts.asked _ mem
  | root lt root => exact starts.roots _ lt root
  | field needed own mem to ih => exact closed.field agrees reads lists needed ih own mem to
  | unwind mem long _ to ih => exact starts.handlers _ mem long (ih _ .here) _ to
  | @support i lt flag frame own t to below ih =>
    have at_ := bang_at lt
    have needed : Needs l i := .support lt flag frame own to below
    obtain ⟨f,file⟩ : ∃ f, l.pieces.all[i]!.file = some f := by
      cases h : l.pieces.all[i]!.file with
      | none => simp [Job.targets,h] at to
      | some f => exact ⟨f,rfl⟩
    obtain ⟨o,object⟩ := plain.files i _ f at_ flag file
    obtain ⟨n,has⟩ := has_some lists reads at_ file object
    refine kept_here at_ has ?_
    -- The field that leads to `t`.
    have whole := to
    unfold Job.targets at to
    rw [file] at to
    obtain ⟨y,mem,h⟩ := List.mem_flatMap.mp to
    obtain ⟨e,end_,h⟩ := List.mem_filterMap.mp h
    obtain ⟨⟨t',off⟩,reach,rfl⟩ := Option.map_eq_some_iff.mp h
    dsimp only at below ih
    obtain ⟨k,m0,j0,g,s,atoms,a,inside,file',hs,ha,hf,hj,_,is⟩ := lists.only i _ f at_ file
    obtain ⟨q,parts,read⟩ := reads.files f o g object file'
    have well := reads.sound g (Array.mem_of_getElem? file')
    have file_ : l.job.resolved.files[f]! = g := by rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,file']; rfl
    rw [file_] at end_
    have names := reads.apart i needed
    have kept' : ∀ s', g.sections[l.pieces.all[i]!.section_]? = some s' → s'.dropped = false ∧ isInfo s' = false ∧ isFrames s' = false := by
      intro s' hs'
      rw [is] at hs' names
      cases hs.symm.trans hs'
      have ⟨plain_,info⟩ := lists.loaded f k m0 g s file' hs hf
      exact ⟨plain_,by rw [← Bool.not_eq_true]; exact fun h => reads.own f o object (info h),by
        unfold isFrames
        have : (s.name == "__eh_frame") = false := by simpa [Piece.ofAtom] using names.1
        simp [this]⟩
    obtain ⟨section_,at_n,ordinary⟩ : ∃ t, q.held.sections[n]? = some t ∧ t.flags &&& 0x8000000 ≠ 0 ∧ t.name ≠ "__eh_frame" ∧ t.name ≠ "__compact_unwind" := by
      obtain ⟨f',q',ps,a0,b0,hf',ho,hq',hps,memP,_⟩ := has
      rw [file] at hf'; cases hf'
      cases parts.symm.trans hq'
      rw [is] at hps names flag
      have ⟨plain_,info⟩ := lists.loaded f k m0 g s file' hs hf
      obtain ⟨t',ht',name,flags⟩ := read.named k s ps hs plain_ (by rw [← Bool.not_eq_true]; exact fun h => reads.own f o object (info h)) hps _ memP
      exact ⟨t',ht',by rw [flags]; exact flag,by rw [name]; exact names⟩
    have support := closed.supports o q n section_ parts at_n ordinary.1 (fun t ht => by cases at_n.symm.trans ht; exact ordinary.2)
    -- `t` is kept, and in atom `m`, so that is live.
    have there := ih t' .here
    have live : ∀ {o' m p'}, l.pieces.all[t']? = some p' → w.Has x p' o' m → w.live o' m := by
      intro o' m p' hp' has'
      obtain ⟨f',_,_,_,_,own',object',_⟩ := id has'
      unfold Walked.Keeps at there
      rw [at_bang hp',own'] at there
      dsimp only at there
      rw [object'] at there
      obtain ⟨n',has'',live⟩ := there
      obtain ⟨_,rfl⟩ := has_one lists reads hp' has' has''
      exact live
    rcases points (L := w.literals o) lists file' well.1 well.2 read at_ file has object parts kept' (reads.own f o object) (fun i s t => reads.aliases f o g i s t object file') mem end_ reach with ⟨m,p',refers,hp',has'⟩ | ⟨name,refers,to_⟩ | crosses
    · exact support _ refers (.inl (live hp' has'))
    · obtain ⟨⟨t2,off2⟩,found,same⟩ := Option.map_eq_some_iff.mp to_
      cases same
      cases hn : l.job.resolved.home (l.job.resolved.named name) with
      | inside f' k' a' =>
        rw [hn] at found
        have found : l.pieces.locate l.job.resolved f' k' a' = some (t2,off2) := found
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,all,_⟩ := located_atom lists found
        obtain ⟨o',object'⟩ := plain.reasons i _ t2 _ f' at_ flag whole all rfl
        obtain ⟨m,to_,around⟩ := agrees.leads name f' k' a' o' (.inr ⟨o,q,n,parts,refers⟩) hn object'
        obtain ⟨p',hp',has'⟩ := located_has lists reads found object' around
        exact support _ refers (.inr ⟨name,(o',m),rfl,to_,live hp' has'⟩)
      | common c =>
        rw [hn] at found
        obtain ⟨i',hi,e⟩ := Option.map_eq_some_iff.mp (show (l.pieces.commons[c]?).map (·,0) = some (t2,off2) from found)
        cases e
        obtain ⟨p',hp',none_⟩ := lists.commons c _ hi
        unfold Walked.Keeps at there
        rw [at_bang hp',none_] at there
        obtain ⟨c',hc',uses⟩ := there
        cases lists.one c c' _ hi hc'
        exact support _ refers (.inl (plain.aliases i _ f o q n name c at_ flag file object parts has refers hn uses))
      | _ => rw [hn] at found; cases found
    · obtain ⟨m,p',literal,hp',has'⟩ := agrees.crosses i _ f o n t' e y at_ file object has (.inr flag) mem (by rw [file_]; exact end_) crosses
      exact support _ (.literal literal) (.inl (live hp' has'))

end Bald
end MachoLink
