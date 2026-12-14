import RelrDualHistory

/-!
Loading the final published image. Read the two actual tables again
through virtual addresses and issue each operation in any order. The
word used by RELR is read from the mapped bytes when the operation runs.
RELA instead takes an explicit, possibly unrelated, addend.
-/
namespace Relr.Dual

open History Refinement Store FileHistory MappedHistory Mixed

def operations (d : Layouts) (f : File) : Option (List Action) := do
  let mapped := image d.relr (disk f)
  let table := (reopen 8 false (direct d.relr) mapped).image.table
  let other := (reopen 8 false (direct d.rela) mapped).image.table
  let rows ← decodeRela other
  return actions 8 false table rows

def applied (d : Layouts) (f : File) (bias : Nat) (ops : List Action) :=
  ops.foldl (Elf.update 8 bias) (virtual d.relr f)

def intended (p : Plan) (bias : Nat) (a : Action) :=
  (a.explicitValue.getD (p.relr.words a.site) + bias) % modulus 8

variable {d : Layouts} {p : Plan} {f : File}

theorem operations_exact (static : Static d) (r : Ready d p f) :
    operations d f = some p.actions := by
  have left : reopen 8 false (direct d.relr) (image d.relr (disk f)) =
      Decisions.render 8 false p.relr := (reopen_virtual static.left false r.left).trans r.packed
  have right : (reopen 8 false (direct d.rela) (image d.relr (disk f))).image.table =
      encodeRela p.rela :=
    (congrArg (fun s : State => s.image.table) (reopen_virtual static.right false r.right)).trans r.explicit
  simp only [operations, left, right, rela_roundtrip r.valid.bounded, Option.bind_eq_bind,
    Option.some_bind, actions, rendered _ r.valid.packed]
  rfl

private theorem initial_word (static : Static d) (r : Ready d p f)
    (q : Nat) (hq : q ∈ d.relr.fields) :
    Elf.peek 8 (virtual d.relr f) q = p.relr.words q := by
  have eq : memory 8 false d.left f = p.relr.words :=
    congrArg (fun s : State => s.image.words) r.packed
  have same := congrFun ((memory_virtual static.left false f).trans eq) q
  simpa [memory, direct, hq, fetch, order, Elf.peek] using same

private theorem count_once {xs : List Nat} (unique : xs.Nodup) (q : Nat) :
    xs.count q = if q ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no, rest⟩ := List.nodup_cons.mp unique
    by_cases eq : x = q
    · subst x; simp [List.count_cons, ih rest, no]
    · simp [List.count_cons, ih rest, eq, Ne.symm eq]

theorem visits_exact (r : Ready d p f) {ops : List Action} (perm : ops.Perm p.actions)
    (q : Nat) :
    Mixed.visits ops q = if q ∈ p.sites then 1 else 0 := by
  have pm := perm.map Action.site
  rw [action_sites] at pm
  rw [Mixed.visits, count_once (pm.nodup_iff.mpr r.valid.unique)]
  simp only [pm.mem_iff]

private theorem frame_word (m : File) (ops : List Action) (bias q : Nat)
    (apart : ∀ a ∈ ops, Apart a.site 8 q 8) :
    read (ops.foldl (Elf.update 8 bias) m) q 8 = read m q 8 := by
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  exact Elf.frame 8 bias m ops _ (by
    intro a ha
    have gap := apart a ha
    unfold Apart at gap
    omega)

private theorem hit (static : Static d) (ops : List Action) (bias : Nat)
    (valid : ∀ a ∈ ops, a.site ∈ d.relr.fields) (distinct : (ops.map Action.site).Nodup)
    (m : File) (a : Action) (ha : a ∈ ops) :
    read (ops.foldl (Elf.update 8 bias) m) a.site 8 =
      order false (octets 8 ((a.explicitValue.getD (Elf.peek 8 m a.site) + bias) % modulus 8)) := by
  induction ops generalizing m with
  | nil => contradiction
  | cons b ops ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.forall_mem_cons] at valid
    have gap (x : Action) (hx : x ∈ ops) : Apart b.site 8 x.site 8 :=
      static.separate b.site valid.1 x.site (valid.2 x hx)
        (fun eq => distinct.1 (List.mem_map.mpr ⟨x, hx, eq.symm⟩))
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ha with eq | ha
    · subst a
      rw [frame_word _ _ _ _ (fun x hx => Or.symm (gap x hx))]
      unfold Elf.update
      have back := read_write m (⟨b.site, order false (octets 8
        ((b.explicitValue.getD (Elf.peek 8 m b.site) + bias) % modulus 8))⟩ : Write)
      simpa only [word_size] using back
    · rw [ih valid.2 distinct.2 _ ha]
      have same : Elf.peek 8 (Elf.update 8 bias m b) a.site = Elf.peek 8 m a.site :=
        congrArg value (frame_word m [b] bias a.site (by simpa using gap a ha))
      rw [same]

structure Loaded (d : Layouts) (f : File) (p : Plan) (bias : Nat) (ops : List Action) : Prop where
  visits : ∀ q, Mixed.visits ops q = if q ∈ p.sites then 1 else 0
  exactBytes : ∀ a ∈ p.actions,
    read (applied d f bias ops) a.site 8 = order false (octets 8 (intended p bias a))
  words : ∀ a ∈ p.actions, Elf.peek 8 (applied d f bias ops) a.site = intended p bias a
  frame : ∀ q, (∀ x ∈ p.sites, q < x ∨ x + 8 ≤ q) → applied d f bias ops q = virtual d.relr f q

theorem loaded (static : Static d) (r : Ready d p f) (bias : Nat)
    {ops : List Action} (perm : ops.Perm p.actions) :
    Loaded d f p bias ops := by
  have site (a : Action) (ha : a ∈ p.actions) : a.site ∈ p.sites := by
    rw [← action_sites]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  have fields (a : Action) (ha : a ∈ ops) : a.site ∈ d.relr.fields :=
    r.valid.covered _ (site a (perm.mem_iff.mp ha))
  have distinct := (perm.map Action.site).nodup_iff.mpr (by rw [action_sites]; exact r.valid.unique)
  have bytes (a : Action) (ha : a ∈ p.actions) :
      read (applied d f bias ops) a.site 8 = order false (octets 8 (intended p bias a)) := by
    rw [applied, hit static ops bias fields distinct _ a (perm.mem_iff.mpr ha),
      initial_word static r _ (r.valid.covered _ (site a ha))]
    rfl
  refine ⟨visits_exact r perm, bytes, ?_, ?_⟩
  · intro a ha
    rw [Elf.peek, bytes a ha]
    have fit : intended p bias a < 256^8 := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have h := readSerialized 8 false [intended p bias a] (by simp [fit])
    simpa [serialize, readWords, List.take_of_length_le
      (show (order false (octets 8 (intended p bias a))).length ≤ 8 by simp), order] using h
  · intro q away
    exact Elf.frame 8 bias _ _ q (fun a ha => away _ (site a (perm.mem_iff.mp ha)))

private theorem same_eight {g h : File} {o q : Nat} (eq : read g o 8 = read h o 8)
    (hit : o ≤ q ∧ q < o + 8) : g q = h q := by
  let i := q - o
  have hi : i < (read g o 8).length := by rw [read_length]; omega
  have hj : i < (read h o 8).length := by rw [read_length]; omega
  have same : (read g o 8)[i]'hi = (read h o 8)[i]'hj := by simp [eq]
  rw [read_at, read_at, show o + i = q by omega] at same
  exact same

/-- The same *bytes*, even at unaligned addresses crossing a word,
are produced in every operation order. -/
theorem independent {xs ys : List Action} {bias : Nat}
    (x : Loaded d f p bias xs) (y : Loaded d f p bias ys) :
    applied d f bias xs = applied d f bias ys := by
  funext q
  by_cases inside : ∃ a ∈ p.actions, a.site ≤ q ∧ q < a.site + 8
  · obtain ⟨a, ha, hit⟩ := inside
    exact same_eight ((x.exactBytes a ha).trans (y.exactBytes a ha).symm) hit
  · have outside : ∀ a ∈ p.sites, q < a ∨ a + 8 ≤ q := by
      intro a ha
      rw [← action_sites] at ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have miss : ¬ (b.site ≤ q ∧ q < b.site + 8) := fun h => inside ⟨b, hb, h⟩
      omega
    exact (x.frame q outside).trans (y.frame q outside).symm

end Relr.Dual
