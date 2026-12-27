import Blit

/-! Writes that meet no other one can be stored in any order. -/

open bald_elf_replace_elf.copies
namespace AnyOrder

/-- Bytes to write and where. -/
abbrev W (α : Type) := Nat × List α

def put {α} (image : List α) (w : W α) : List α := blit image w.1 w.2

/-- `w` writes the byte at `i`. -/
def Covers {α} (i : Nat) (w : W α) : Prop := w.1 ≤ i ∧ i < w.1 + w.2.length

instance {α} (i : Nat) (w : W α) : Decidable (Covers i w) := inferInstanceAs (Decidable (_ ∧ _))

/-- One ends before the other starts. -/
def Apart {α} (v w : W α) : Prop := v.1 + v.2.length ≤ w.1 ∨ w.1 + w.2.length ≤ v.1

theorem put_length {α} {image : List α} {ws : List (W α)} (fits : ∀ w ∈ ws, w.1 + w.2.length ≤ image.length) :
    (ws.foldl put image).length = image.length := by
  induction ws generalizing image with
  | nil => rfl
  | cons w ws ih =>
    have l : (put image w).length = image.length := blit_length (fits w (by simp))
    rw [List.foldl_cons,ih (fun v m => by rw [l]; exact fits v (by simp [m])),l]

/-- Each byte is the one of the last write that covers it. -/
theorem byte {α} {image : List α} {ws : List (W α)} (fits : ∀ w ∈ ws, w.1 + w.2.length ≤ image.length) (i : Nat) :
    (ws.foldl put image)[i]? = match ws.reverse.find? (Covers i ·) with | some w => w.2[i - w.1]? | none => image[i]? := by
  suffices ∀ rs : List (W α), (∀ w ∈ rs, w.1 + w.2.length ≤ image.length) →
      (rs.reverse.foldl put image)[i]? = match rs.find? (Covers i ·) with | some w => w.2[i - w.1]? | none => image[i]? by
    simpa using this ws.reverse (by simpa using fits)
  intro rs fits
  induction rs with
  | nil => rfl
  | cons w rs ih =>
    have fit := fun v m => fits v (List.mem_cons_of_mem w m)
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,put,
      blit_get (by rw [put_length (by simpa using fit)]; exact fits w (by simp)),List.find?_cons]
    by_cases h : Covers i w
    · rw [ite_eq_left (show w.1 ≤ i ∧ _ from h)]; simp [h]
    · rw [ite_eq_right (show ¬ (w.1 ≤ i ∧ _) from h),ih fit]; simp [h]

/-- `cut` holds the bytes of the writes in `ws`, in any pieces and in any order. -/
def Cut {α} (ws cut : List (W α)) : Prop := ∀ i,
  (∀ p ∈ cut, Covers i p → ∃ w ∈ ws, Covers i w ∧ p.2[i - p.1]? = w.2[i - w.1]?) ∧ ∀ w ∈ ws, Covers i w → ∃ p ∈ cut, Covers i p

private theorem find_same {α} {xs : List α} {p q : α → Bool}
    (agree : ∀ v ∈ xs, p v = q v) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    rw [List.find?_cons,List.find?_cons,agree v (by simp),ih (fun x m => agree x (by simp [m]))]

/-- **Any order.** Of the writes `ws`, those marked in `alone` meet no other. Storing these first, in any pieces and any order, and
then the others in their order gives the bytes of all writes one after the other. -/
theorem any_order {α} {image : List α} {ws : List (W α)} {alone : List Bool} {cut : List (W α)} (whole : alone.length = ws.length)
    (fits : ∀ w ∈ ws, w.1 + w.2.length ≤ image.length) (small : ∀ p ∈ cut, p.1 + p.2.length ≤ image.length)
    (apart : (ws.zip alone).Pairwise fun v w => v.2 = true ∨ w.2 = true → Apart v.1 w.1)
    (pieces : Cut (((ws.zip alone).filter (·.2)).map (·.1)) cut) :
    (cut ++ ((ws.zip alone).filter (!·.2)).map (·.1)).foldl put image = ws.foldl put image := by
  generalize ez : ws.zip alone = z at *
  have all : ws = z.map (·.1) := by rw [← ez,List.map_fst_zip (by omega)]
  subst all
  apply List.ext_getElem?
  intro i
  rw [byte (by
    intro w m
    rcases List.mem_append.mp m with m | m
    · exact small w m
    · obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
      exact fits _ (List.mem_map_of_mem (List.mem_filter.mp n).1)),byte fits]
  have pairs : z.Pairwise (fun v w => v = w ∨ (v.2 = true ∨ w.2 = true → Apart v.1 w.1)) :=
    apart.imp fun h => .inr h
  have one : ∀ v ∈ z, ∀ w ∈ z, v.2 = true → Covers i v.1 → Covers i w.1 → v = w := by
    intro v mv w mw a cv cw
    by_cases same : v = w
    · exact same
    · have both := pairs.forall_of_forall_of_flip (fun _ _ => .inl rfl)
        (apart.imp fun h => .inr fun k => (h k.symm).symm) mv mw
      have := both.resolve_left same (.inl a)
      unfold Covers at cv cw; unfold Apart at this; omega
  rw [List.reverse_append,List.find?_append]
  by_cases h : ∃ v ∈ z, v.2 = true ∧ Covers i v.1
  · obtain ⟨v,mv,a,cv⟩ := h
    have right : (z.map (·.1)).reverse.find? (Covers i ·) = some v.1 := by
      cases e : (z.map (·.1)).reverse.find? (Covers i ·) with
      | none => exact absurd cv (by simpa using List.find?_eq_none.mp e v.1 (List.mem_reverse.mpr (List.mem_map_of_mem mv)))
      | some w =>
        have m := List.mem_of_find?_eq_some e
        have c := List.find?_some e
        simp only [List.mem_reverse,List.mem_map] at m
        obtain ⟨w,m,rfl⟩ := m
        rw [one v mv w m a cv (by simpa using c)]
    have none_ : ((z.filter (!·.2)).map (·.1)).reverse.find? (Covers i ·) = none := by
      rw [List.find?_eq_none]
      intro w m c
      simp only [List.mem_reverse,List.mem_map,List.mem_filter] at m
      obtain ⟨w,⟨m,no⟩,rfl⟩ := m
      rw [← one v mv w m a cv (by simpa using c),a] at no
      cases no
    rw [right,none_,Option.none_or]
    obtain ⟨p,mp,cp⟩ := (pieces i).2 v.1 (List.mem_map_of_mem (List.mem_filter.mpr ⟨mv,a⟩)) cv
    cases e : cut.reverse.find? (Covers i ·) with
    | none => exact absurd cp (by simpa using List.find?_eq_none.mp e p (by simpa using mp))
    | some q =>
      obtain ⟨w,m,c,same⟩ := (pieces i).1 q (by simpa using List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)
      obtain ⟨w,n,rfl⟩ := List.mem_map.mp m
      rw [← one v mv w (List.mem_filter.mp n).1 a cv c] at same
      exact same
  · have none_ : cut.reverse.find? (Covers i ·) = none := by
      rw [List.find?_eq_none]
      intro p m c
      obtain ⟨w,m,c,_⟩ := (pieces i).1 p (by simpa using m) (by simpa using c)
      obtain ⟨w,n,rfl⟩ := List.mem_map.mp m
      exact h ⟨w,(List.mem_filter.mp n).1,(List.mem_filter.mp n).2,c⟩
    rw [none_,Option.or_none,← List.map_reverse,← List.map_reverse,List.find?_map,List.find?_map,← List.filter_reverse,List.find?_filter]
    congr 2
    apply find_same
    intro v m
    have := fun a c => h ⟨v,by simpa using m,a,c⟩
    cases e : v.2 <;> simp_all

#print axioms any_order
end AnyOrder
