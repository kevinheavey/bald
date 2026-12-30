import WasmPlacing
import WasmLinkNumbered

/-! From `Placing` to `Laid`, the part of stage `Numbers` about memory. -/
open WasmLink.Meaning
namespace WasmPlace
variable {K : Type} {r : Rules K}

/-- Whose block a segment is in. -/
def Rules.owner (r : Rules K) (k : K) : Owner K := match r.pool? k with
  | none => .own k
  | some (j, _) => .pool j

def Row.block (x : Row K) : Block := ⟨x.2.1, x.2.2⟩

theorem Placing.Ordered.blocks {rows : List (Row K)} : ∀ {low high : Nat}, Placing.Ordered low rows high → Blocks low (rows.map Row.block) high := by
  induction rows with
  | nil => exact fun h => h
  | cons x rest ih => exact fun h => ⟨h.1, ih h.2⟩

/-- A block of a segment's own is at the address that the segment got. -/
theorem Placing.owned {n e base base' ks xs rows} (h : Placing r n base ks xs e base' rows) {k a s} (mem : (.own k, a, s) ∈ rows) :
    s = r.size k ∧ ∃ i : Nat, ks[i]? = some k ∧ xs[i]? = some a := by
  induction h with
  | nil => cases mem
  | gap _ _ ih => exact ih mem
  | own _ _ _ ih =>
    rcases List.mem_cons.mp mem with e | mem
    · cases e; exact ⟨rfl, 0, rfl, rfl⟩
    · obtain ⟨sz, i, one, two⟩ := ih mem
      exact ⟨sz, i+1, by simpa using one, by simpa using two⟩
  | first _ _ _ ih =>
    rcases List.mem_cons.mp mem with e | mem
    · cases e
    · obtain ⟨sz, i, one, two⟩ := ih mem
      exact ⟨sz, i+1, by simpa using one, by simpa using two⟩
  | again _ _ _ ih =>
    obtain ⟨sz, i, one, two⟩ := ih mem
    exact ⟨sz, i+1, by simpa using one, by simpa using two⟩

/-- How the numbers of a link's data come from a placement. `key` says which segment of the linker a file's segment is. -/
structure Read (r : Rules K) (ks : List K) (xs : List Nat) (base : Nat → Option Nat) (key : Nat → Nat → K) (l : Link) (im : Image) : Prop where
  /-- Each placed segment is in the list, and what a number covers is within its block. -/
  data : ∀ f s p n x, im.at (.data f s p) = some n → l.span? (.data f s p) n = some x → ∃ (i : Nat) (a : Nat), ks[i]? = some (key f s) ∧ xs[i]? = some a ∧
    match r.pool? (key f s) with
    | none => a ≤ n ∧ n+x.size ≤ a+r.size (key f s)
    | some (j, _) => ∃ b, base j = some b ∧ b ≤ n ∧ n+x.size ≤ b+r.length j
  /-- Different segments of files are different ones here. -/
  apart : ∀ f s g t, (l.segment? f s).isSome = true → (l.segment? g t).isSome = true → key f s ∈ ks → key g t ∈ ks → key f s = key g t → (f, s) = (g, t)
  /-- Only strings are merged. -/
  strings : ∀ f s a, key f s ∈ ks → (r.pool? (key f s)).isSome = true → l.segment? f s = some a → Segment.strings a.1 = true
  whole : ∀ f s p, (im.at (.data f s p)).isSome = true → ∀ a, l.segment? f s = some a → Segment.strings a.1 = false → p = 0

open Classical in
/-- **`Laid`**, with the word that marks shared memory as filled behind the data, if there is one. -/
theorem laid {n e base ks xs rows key} {l : Link} {im : Image} (h : Placing r n (fun _ => none) ks xs e base rows) (once : ks.Nodup)
    (read : Read r ks xs base key l im) {high : Nat} (above : e ≤ high)
    (flag : ∀ a, im.at (.made flagName) = some a → e ≤ a ∧ a+4 ≤ high) :
    ∃ blocks home, Laid l im n high blocks home := by
  let tail : List Block := match im.at (.made flagName) with
    | some a => [⟨a, 4⟩]
    | none => []
  let home : Nat → Nat → Option Nat := fun f s => if key f s ∈ ks then rows.findIdx? fun x => x.1 = r.owner (key f s) else none
  -- The block that a segment's home names is its own, or that of its pool.
  have found : ∀ {f s i}, home f s = some i → key f s ∈ ks ∧ i < rows.length ∧ ∃ x, rows[i]? = some x ∧ x.1 = r.owner (key f s) := by
    intro f s i hi
    simp only [home] at hi
    split at hi
    next mem =>
      obtain ⟨lt, is, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      exact ⟨mem, lt, _, List.getElem?_eq_getElem lt, by simpa using is⟩
    · cases hi
  refine ⟨rows.map Row.block ++ tail, home, ?_, ?_, ?_, read.whole, ?_⟩
  · refine h.ordered.blocks.append (high := high) ?_
    cases at_ : im.at (.made flagName) with
    | none => simp only [tail, at_]; exact above
    | some a => simp only [tail, at_]; exact flag a at_
  · intro f s p m x hm hx
    obtain ⟨i, a, hk, ha, part⟩ := read.data f s p m x hm hx
    have mem : key f s ∈ ks := List.mem_of_getElem? hk
    -- There is a row with this owner, and each such row is the right one.
    have right : (∃ y ∈ rows, y.1 = r.owner (key f s)) ∧ ∀ y ∈ rows, y.1 = r.owner (key f s) → y.2.1 ≤ m ∧ m+x.size ≤ y.2.1+y.2.2 := by
      unfold Rules.owner
      rcases h.at_ hk ha with ⟨free, _, row⟩ | ⟨j, off, b, inside, placed, _⟩
      · rw [free] at part ⊢
        refine ⟨⟨_, row, rfl⟩, ?_⟩
        rintro ⟨_, b, z⟩ hy rfl
        obtain ⟨rfl, i', hk', hb⟩ := h.owned hy
        have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hk).1 once).mp (hk.trans hk'.symm)
        subst this
        cases ha.symm.trans hb
        exact part
      · rw [inside] at part ⊢
        obtain ⟨b', hb', part⟩ := part
        refine ⟨⟨_, h.pools placed rfl, rfl⟩, ?_⟩
        rintro ⟨_, b, z⟩ hy rfl
        obtain ⟨_, hb, rfl⟩ := h.fresh hy
        cases hb.symm.trans hb'
        exact part
    obtain ⟨⟨y, hy, own⟩, all⟩ := right
    have some_ : (rows.findIdx? fun x => x.1 = r.owner (key f s)).isSome = true := by
      rw [List.findIdx?_isSome, List.any_eq_true]
      exact ⟨y, hy, by simpa using own⟩
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp some_
    have homed : home f s = some i := by simp only [home, mem, ite_true]; exact hi
    obtain ⟨_, lt, z, hz, own⟩ := found homed
    refine ⟨i, z.block, homed, ?_, all z (List.mem_of_getElem? hz) own⟩
    rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map, hz]; rfl
  · intro f s g t i hf hg ne a b ha hb
    obtain ⟨m1, _, x, hx, o1⟩ := found hf
    obtain ⟨m2, _, y, hy, o2⟩ := found hg
    cases hx.symm.trans hy
    have same : r.owner (key f s) = r.owner (key g t) := o1.symm.trans o2
    unfold Rules.owner at same
    cases p1 : r.pool? (key f s) with
    | none =>
      cases p2 : r.pool? (key g t) with
      | none => rw [p1, p2] at same; injection same with same; exact absurd (read.apart _ _ _ _ (by simp [ha]) (by simp [hb]) m1 m2 same) ne
      | some _ => rw [p1, p2] at same; cases same
    | some _ =>
      cases p2 : r.pool? (key g t) with
      | none => rw [p1, p2] at same; cases same
      | some _ => exact ⟨read.strings _ _ _ m1 (by simp [p1]) ha, read.strings _ _ _ m2 (by simp [p2]) hb⟩
  · intro a at_
    refine ⟨rows.length, ?_, fun f s hi => ?_⟩
    · rw [List.getElem?_append_right (by simp)]
      simp [tail, at_]
    · exact absurd (found hi).2.1 (by omega)

#print axioms laid
end WasmPlace
