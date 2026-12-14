import RelrDualCompact

/-!
Realize the compacted order using only the sparse row writes. A row
has 24 bytes, independent of whether it is a relative relocation. A
single contiguous replacement of the nonrelative suffix may follow.
-/
namespace Relr.Dual.Compact

open Store FileHistory

variable {α : Type} (gone : α → Bool)

def address (o i : Nat) := o + i*24

def patches (wire : α → List Nat) (o : Nat) (edits : List (Nat × α)) : List Write :=
  edits.map fun r => ⟨address o r.1, wire r.2⟩

def raw (wire : α → List Nat) (xs : List α) := xs.bind wire

def holds (wire : α → List Nat) (f : File) (o : Nat) (xs : List α) :=
  read f o (24 * xs.length) = raw wire xs

def Inside (a n : Nat) (ws : List Write) : Prop :=
  ∀ w ∈ ws, a ≤ w.offset ∧ stop w ≤ a + n

private theorem next (o i : Nat) : address o (i+1) = address o i + 24 := by
  unfold address; omega

private theorem concatenated (f : File) (o n m : Nat) :
    read f o (n + m) = read f o n ++ read f (o + n) m := by
  simp [Store.read, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

variable {wire : α → List Nat}

theorem raw_size (xs : List α) (w : ∀ a, (wire a).length = 24) :
    (raw wire xs).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold raw at *
    rw [List.bind_cons, List.length_append, w, ih, List.length_cons]
    omega

theorem divides (w : ∀ a, (wire a).length = 24) (f : File) (o : Nat) (xs ys : List α) :
    holds wire f o (xs ++ ys) ↔
      holds wire f o xs ∧ holds wire f (o + 24 * xs.length) ys := by
  simp only [holds, raw, List.length_append, Nat.mul_add, concatenated, List.bind_append]
  constructor
  · intro h
    exact List.append_inj h ((read_length _ _ _).trans (raw_size _ w).symm)
  · intro h; rw [h.1, h.2]

private theorem one (w : ∀ a, (wire a).length = 24) (f : File) (o i : Nat) (a : α)
    (xs : List α) :
    holds wire f (address o i) (a :: xs) ↔
      read f (address o i) 24 = wire a ∧ holds wire f (address o (i+1)) xs := by
  have h := divides w f (address o i) [a] xs
  simpa [holds, next, raw] using h

private theorem written (w : ∀ a, (wire a).length = 24)
    (f : File) (o : Nat) (a : α) : read (applyWrite f ⟨o, wire a⟩) o 24 = wire a := by
  simpa only [w] using read_write f ⟨o, wire a⟩

private theorem put (w : ∀ a, (wire a).length = 24) (f : File) (o i : Nat) (x : α)
    (xs : List α) (edits : List (Nat × α))
    (tail : holds wire (queue (applyWrite f ⟨address o i, wire x⟩) (patches wire o edits))
      (address o (i+1)) xs)
    (bound : Inside (address o (i+1)) (24 * xs.length) (patches wire o edits)) :
    holds wire (queue f (patches wire o ((i,x) :: edits))) (address o i) (x :: xs) ∧
      Inside (address o i) (24 * (x :: xs).length) (patches wire o ((i,x) :: edits)) := by
  simp only [patches, List.map_cons, queue_cons] at *
  rw [one w]
  have eq := next o i
  refine ⟨⟨?_, tail⟩, ?_⟩
  · rw [read_frame _ _ _ _ (by
      intro a ha
      have h := (bound _ ha).1
      exact .inr (by omega))]
    exact written w f _ _
  · intro a ha
    rw [List.length_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · simp only [stop, w]; omega
    · obtain ⟨start, last⟩ := bound a h
      exact ⟨by omega, by omega⟩

/-- Every live record is read correctly after *only* the selected row
writes are issued. All writes are within the new live prefix. -/
private theorem realize (w : ∀ a, (wire a).length = 24) (o i : Nat)
    (xs supply : List α) (f : File) (prior : holds wire f (address o i) xs)
    (ok : xs.length ≤ (survivors gone xs).length + supply.length) :
    let ws := patches wire o (scatter gone i xs supply)
    let out := dense gone xs supply
    holds wire (queue f ws) (address o i) out ∧
    Inside (address o i) (24 * out.length) ws := by
  induction xs generalizing supply i f with
  | nil =>
    clear ok prior
    induction supply generalizing i f with
    | nil => simp [scatter, patches, dense, holds, Store.read, raw, Inside]
    | cons y ys ih =>
      simp only [scatter, dense]
      obtain ⟨tail, bound⟩ := ih (i+1) (applyWrite f ⟨address o i, wire y⟩)
      exact put w f _ _ _ _ _ tail bound
  | cons x xs ih =>
    rw [one w] at prior
    have eq := next o i
    cases goneX : gone x with
    | true =>
      have skip : survivors gone (x :: xs) = survivors gone xs := by simp [survivors, goneX]
      rw [skip, List.length_cons] at ok
      cases supply with
      | nil =>
        have h := holes_length gone xs i
        simp only [List.length_nil] at ok
        omega
      | cons y ys =>
        rw [List.length_cons] at ok
        let g := applyWrite f ⟨address o i, wire y⟩
        have same : holds wire g (address o (i+1)) xs := by
          rw [holds, read_disjoint _ _ _ _ (by simp only [w]; exact .inl (by omega))]
          exact prior.2
        obtain ⟨tail,bound⟩ := ih (i+1) ys g same (by omega)
        simp only [scatter, dense, goneX, if_true]
        exact put w f _ _ _ _ _ tail bound
    | false =>
      have stay : survivors gone (x :: xs) = x :: survivors gone xs := by simp [survivors, goneX]
      rw [stay, List.length_cons, List.length_cons] at ok
      obtain ⟨tail,bound⟩ := ih (i+1) supply f prior.2 (by omega)
      dsimp only
      rw [scatter.eq_def]
      simp only [dense, goneX, Bool.false_eq_true, if_false, List.length_cons]
      rw [one w]
      refine ⟨⟨?_,tail⟩, ?_⟩
      · rw [read_frame]
        · exact prior.1
        · intro a ha; have lo := (bound _ ha).1; exact .inr (by omega)
      · intro a ha
        obtain ⟨start,last⟩ := bound a ha
        exact ⟨by omega, by omega⟩

theorem sparse_wire (w : ∀ a, (wire a).length = 24) (old coming : List α)
    (o : Nat) (f : File) (prior : holds wire f o old) :
    let ws := patches wire o (sparse gone old coming)
    holds wire (queue f ws) o (compact gone old coming) ∧
    Inside o (24 * split gone old coming) ws := by
  have head : holds wire f o (front gone old coming) := by
    have eq := List.take_append_drop (split gone old coming) old
    exact ((divides w f o (front gone old coming) (old.drop (split gone old coming))).mp
      (by rw [front, eq]; exact prior)).1
  have ok : (front gone old coming).length ≤ (survivors gone (front gone old coming)).length +
      (replacements gone old coming).length := by
    rw [balance, front, List.length_take]; exact Nat.min_le_left _ _
  have out := realize gone w o 0 _ _ f head ok
  have siz := (sparse_exact gone old coming).2.2.2
  rw [← siz]
  exact out

/-- The suffix consists of retained nonrelatives followed by the new
nonrelatives in encounter order. It is rebuilt even on a shrinking
prefix. The suffix write may replace records donated to earlier holes. -/
def rewrite (wire : α → List Nat) (o : Nat) (old coming suffix : List α) :=
  let start := o + 24 * split gone old coming
  patches wire o (sparse gone old coming) ++ putAll [⟨start, raw wire suffix⟩]

theorem rewrite_wire (w : ∀ a, (wire a).length = 24) (old coming suffix : List α)
    (o : Nat) (f : File) (prior : holds wire f o old) :
    let ws := rewrite gone wire o old coming suffix
    let out := compact gone old coming ++ suffix
    holds wire (queue f ws) o out ∧ Inside o (24 * out.length) ws := by
  obtain ⟨head, bounds⟩ := sparse_wire gone w old coming o f prior
  have siz := (sparse_exact gone old coming).2.2.2
  dsimp only [rewrite]
  rw [queue_append, putAll_queue, queue_cons, queue_nil, divides w, siz,
    List.length_append, siz]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [holds, siz, read_disjoint _ _ _ _ (.inr (Nat.le_refl _))]
    rw [← siz]; exact head
  · rw [holds]
    simpa only [raw_size _ w] using
      (read_write (queue f (patches wire o (sparse gone old coming)))
        ⟨o + 24 * split gone old coming, raw wire suffix⟩)
  · intro a ha
    rcases List.mem_append.mp ha with kept | last
    · obtain ⟨start,finish⟩ := bounds _ kept
      exact ⟨start, by omega⟩
    · obtain rfl := List.mem_singleton.mp (List.mem_filter.mp last).1
      simp only [stop, raw_size _ w]; omega

theorem placed (w : ∀ a, (wire a).length = 24) (old coming suffix : List α)
    (o size : Nat) (f : File) (prior : holds wire f o old)
    (room : o + 24 * (split gone old coming + suffix.length) ≤ size)
    (s : Schedule (rewrite gone wire o old coming suffix)) :
    let ws := rewrite gone wire o old coming suffix
    let result := store size f (s.workers ++ serial ws s.order)
    result.2 ∧ holds wire result.1 o (compact gone old coming ++ suffix) ∧
      ∀ q, q < o ∨ o + 24 * (split gone old coming + suffix.length) ≤ q → result.1 q = f q := by
  obtain ⟨exactBytes, bound⟩ := rewrite_wire gone w old coming suffix o f prior
  rw [List.length_append, (sparse_exact gone old coming).2.2.2] at bound
  have fits : ∀ a ∈ rewrite gone wire o old coming suffix, stop a ≤ size :=
    fun a ha => Nat.le_trans (bound _ ha).2 room
  dsimp only
  rw [store_scheduled _ _ _ _ s.perm s.sorted _ _ s.parallel fits, commit_ok _ fits]
  refine ⟨rfl, exactBytes, ?_⟩
  intro q outside
  apply Store.frame
  intro a ha
  obtain ⟨start,finish⟩ := bound _ ha
  unfold stop at finish
  omega

variable (relative : α → Bool)

/-- Exact relation between sparse and whole-table strategies. This
also handles arbitrary nonrelative rows. Stable partition of a new
batch is expressed here as its two filtered projections. -/
theorem partition (old other new : List α)
    (prefixOnly : ∀ r ∈ old, relative r) (suffixOnly : ∀ r ∈ other, ¬relative r) :
    let incoming := new.filter relative
    let first := compact gone old incoming
    let tail := survivors gone other ++ new.filter (fun x => !relative x)
    let all := survivors gone (old ++ other) ++ new
    first.length = split gone old incoming ∧
    (first ++ tail).Perm all ∧ (∀ r ∈ first, relative r) ∧
    (∀ r ∈ tail, ¬relative r) ∧ all.filter (fun x => !relative x) = tail := by
  let incoming := new.filter relative
  let left := survivors gone old
  let right := survivors gone other
  let tail := new.filter fun x => !relative x
  have l (x : α) (hx : x ∈ left) := prefixOnly x (List.mem_filter.mp hx).1
  have r (x : α) (hx : x ∈ right) := suffixOnly x (List.mem_filter.mp hx).1
  obtain ⟨_,_, perm, size⟩ := sparse_exact gone old incoming
  have first (x : α) (hx : x ∈ compact gone old incoming) := perm.mem_iff.mp hx
  have both : survivors gone (old ++ other) = left ++ right := List.filter_append _ _
  dsimp only
  rw [both]
  refine ⟨size, ?_, ?_, ?_, ?_⟩
  · apply (perm.append_right (right ++ tail)).trans
    have shift := ((List.perm_append_comm (l₁ := incoming) (l₂ := right)).append_right tail).append_left left
    simp only [List.append_assoc] at shift ⊢
    exact shift.trans (((List.filter_append_perm relative new).append_left right).append_left left)
  · intro x hx
    exact (List.mem_append.mp (first x hx)).elim (l x) (fun h => (List.mem_filter.mp h).2)
  · intro x hx
    rcases List.mem_append.mp hx with old | added
    · exact r x old
    · simpa using (List.mem_filter.mp added).2
  · have nl : left.filter (fun x => !relative x) = [] := List.filter_eq_nil.mpr (by
      intro x hx; simp [l x hx])
    have nr : right.filter (fun x => !relative x) = right := List.filter_eq_self.mpr (by
      intro x hx; simp [r x hx])
    rw [List.filter_append, List.filter_append, nl, nr, List.nil_append]

end Relr.Dual.Compact
