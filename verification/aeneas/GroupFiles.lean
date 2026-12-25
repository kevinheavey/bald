import GroupLoaded

/-! The symbols of named files, which `GroupPasses` has in the order of their visits, fall apart into those of each file. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_group_passes
open bald_resolve_extract_pipeline.bald_resolve_group_growing
namespace GroupNotes
open GroupTrack (Notes)
open bald_resolve_extract_pipeline.bald_resolve_scan_order (Visit)

/-! ### Cutting an ordered list -/
theorem take_filter {α : Type} {p : α → Bool} : ∀ {l : List α}, l.Pairwise (fun a b => p b = true → p a = true) → l.takeWhile p = l.filter p := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    rw [List.pairwise_cons] at h
    by_cases c : p a = true
    · rw [List.takeWhile_cons_of_pos c, List.filter_cons_of_pos c, ih h.2]
    · rw [List.takeWhile_cons_of_neg c, List.filter_cons_of_neg c, List.filter_eq_nil_iff.mpr fun b hb => fun pb => c (h.1 b hb pb)]

theorem take_length {α : Type} (p : α → Bool) (l : List α) : l.take (l.takeWhile p).length = l.takeWhile p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases c : p a = true
    · simp only [List.takeWhile_cons_of_pos c, List.length_cons, List.take_succ_cons, ih]
    · simp [List.takeWhile_cons_of_neg c]

theorem drop_length {α : Type} {p : α → Bool} : ∀ {l : List α}, l.Pairwise (fun a b => p b = true → p a = true) → l.drop (l.takeWhile p).length = l.filter (fun a => !p a) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    rw [List.pairwise_cons] at h
    by_cases c : p a = true
    · rw [List.takeWhile_cons_of_pos c, List.filter_cons_of_neg (by simp [c]), List.length_cons, List.drop_succ_cons, ih h.2]
    · rw [List.takeWhile_cons_of_neg c, List.length_nil, List.drop_zero, eq_comm, List.filter_eq_self]
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simp [c]
      · exact (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr fun pb => c (h.1 b hb pb))

/-- What lies between two cuts. -/
theorem between {α : Type} {p q : α → Bool} (l : List α) (hp : l.Pairwise (fun a b => p b = true → p a = true)) (hq : l.Pairwise (fun a b => q b = true → q a = true)) (pq : ∀ a, p a = true → q a = true) :
    (l.drop (l.takeWhile p).length).take ((l.takeWhile q).length - (l.takeWhile p).length) = l.filter fun a => !p a && q a := by
  have same : (l.filter q).takeWhile p = l.takeWhile p := by
    rw [take_filter (hp.sublist (List.filter_sublist)), take_filter hp, List.filter_filter]
    exact List.filter_congr fun a _ => by by_cases h : p a = true <;> simp [h, pq]
  rw [← List.drop_take, take_length, take_filter hq, ← same, drop_length (hp.sublist (List.filter_sublist)), List.filter_filter]

theorem filter_files {α β : Type} (events : α → List β) (p : β → Bool) (c : α → Bool) (l : List α) (one : ∀ a ∈ l, ∀ b ∈ events a, p b = c a) :
    (l.flatMap events).filter p = (l.filter c).flatMap events := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.filter_append, ih fun x hx => one x (List.mem_cons_of_mem _ hx)]
    by_cases h : c a = true
    · rw [List.filter_cons_of_pos h, List.flatMap_cons, List.filter_eq_self.mpr fun b hb => (one a (by simp) b hb).trans h]
    · rw [List.filter_cons_of_neg h, List.filter_eq_nil_iff.mpr fun b hb => by rw [one a (by simp) b hb]; exact h]; rfl

/-! ### Up to which visit the files were read -/
/-- A visit isn't after the last one. -/
def seen (u : Option Visit) (x : Visit) : Bool := match u with
  | none => false
  | some w => decide (place x ≤ place w)
def last (u : Option Visit) (v : Visit) : Option Visit := match u with
  | none => some v
  | some w => some (if place w < place v then v else w)
def cutAt (E : alloc.vec.Vec Eager) (u : Option Visit) : Nat := (E.val.takeWhile fun e => seen u e.1).length

theorem seen_down {u : Option Visit} {x y : Visit} (h : place x ≤ place y) (s : seen u y = true) : seen u x = true := by
  cases u with
  | none => cases s
  | some w => simp only [seen, decide_eq_true_eq] at s ⊢; omega
theorem seen_last (u : Option Visit) (v x : Visit) : seen (last u v) x = (seen u x || decide (place x ≤ place v)) := by
  cases u with
  | none => simp [seen, last]
  | some w =>
    simp only [seen, last]
    rw [← Bool.decide_or, decide_eq_decide]
    split <;> omega

theorem takes_mono {α : Type} {p q : α → Bool} (pq : ∀ a, p a = true → q a = true) (l : List α) : (l.takeWhile p).length ≤ (l.takeWhile q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · simpa [List.takeWhile_cons_of_pos h, List.takeWhile_cons_of_pos (pq a h)] using ih
    · simp [List.takeWhile_cons_of_neg h]

theorem cut_last (E : alloc.vec.Vec Eager) (u : Option Visit) (v : Visit) : max (cutAt E u) (cut E v) = cutAt E (last u v) := by
  cases u with
  | none =>
    have : cutAt E none = 0 := by
      show (E.val.takeWhile fun _ => false).length = 0
      cases E.val <;> rfl
    rw [this, Nat.zero_max]; rfl
  | some w =>
    show max (cut E w) (cut E v) = cut E (if place w < place v then v else w)
    split
    · have : cut E w ≤ cut E v := takes_mono (fun a h => by simp only [decide_eq_true_eq] at h ⊢; omega) _
      omega
    · have : cut E v ≤ cut E w := takes_mono (fun a h => by simp only [decide_eq_true_eq] at h ⊢; omega) _
      omega

/-- The symbols that `allows` reads are those of the files up to its visit that weren't read yet. -/
theorem part_files {E : alloc.vec.Vec Eager} (o : Ordered E) (u : Option Visit) (v : Visit) :
    part E (cutAt E u) (cutAt E (last u v)) = (E.val.filter fun e => !seen u e.1 && seen (last u v) e.1).map Eager.rec := by
  unfold part cutAt
  rw [between E.val (o.imp fun h => seen_down h) (o.imp fun h => seen_down h) fun a h => by rw [seen_last, h]; rfl]
#print axioms part_files

/-! ### The notes of one file -/
/-- What the symbols lead to, one after the other. -/
theorem runs_one {num : List Std.U8 → Nat} {v : Visit} {l : List Rec} : ∀ {U U' : Notes}, (∀ r ∈ l, r.1 = v) → Runs num l U U' →
    ∃ es, U' = noted U v es ∧ (∀ x ∈ es, ∃ r ∈ l, ∃ es', Replays r.2.2 (num r.2.1.val) es' ∧ x ∈ es') ∧ ∀ r ∈ l, ∃ es', Replays r.2.2 (num r.2.1.val) es' ∧ ∀ x ∈ es', x ∈ es := by
  induction l with
  | nil => intro U U' _ h; cases h; exact ⟨[], rfl, by simp, by simp⟩
  | cons r l ih =>
    intro U U' same h
    cases h with
    | @cons _ _ _ es _ one rest =>
      rw [same r (by simp)] at rest
      obtain ⟨es2, rfl, a, b⟩ := ih (fun x hx => same x (List.mem_cons_of_mem _ hx)) rest
      refine ⟨es ++ es2, (List.foldl_append ..).symm, fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact ⟨r, by simp, es, one, hx⟩
        · obtain ⟨y, my, rest⟩ := a x hx; exact ⟨y, List.mem_cons_of_mem _ my, rest⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨es, one, fun x hx => List.mem_append_left _ hx⟩
        · obtain ⟨es', p, q⟩ := b x hx; exact ⟨es', p, fun x hx => List.mem_append_right _ (q x hx)⟩

theorem runs_split {num : List Std.U8 → Nat} {a b : List Rec} : ∀ {U U' : Notes}, Runs num (a ++ b) U U' → ∃ U1, Runs num a U U1 ∧ Runs num b U1 U' := by
  induction a with
  | nil => intro U U' h; exact ⟨U, .nil, h⟩
  | cons r a ih => intro U U' h; cases h with | cons one rest => obtain ⟨U1, x, y⟩ := ih rest; exact ⟨U1, .cons one x, y⟩
#print axioms runs_one
end GroupNotes
