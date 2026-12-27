import DriverProductionApartPieces

/-! Boundary checks for arbitrary successful assignments. -/
namespace DriverProductionApart
open DriverWriters DriverWriters.Separation
variable {σ τ F : Type} [bald_output_apply_types.Foreign σ] [bald_layout_builtin_order.Foreign τ]
  {x : Output} {r : Run x σ τ F} {g k : Group} {i z n : Nat} {t : Tail}

/-- A loaded byte cannot be relabelled or confused with a debug byte.
The proof needs no directory and no actual stores. -/
theorem sourceUnique (a : Source r g i) (b : Source r k i) : g = k := by
  obtain ⟨z,h⟩ := r.located
  have where_ {j : Group} {i : Nat} (src : Source r j i) :
      (∃ m, BaldStage.Zone (x.atEnd z) m i ∧ group x.sections m = j) ∨ j = .inputs ∧ z ≤ i := by
    cases src with
    | part mem init plain lt =>
      obtain ⟨m,f,no,other,zone⟩ := r.part h mem init plain lt
      exact .inl ⟨m,zone,by simp [group,f,no,other]⟩
    | unloaded at_ off lt =>
      have := h.unloaded at_ off
      exact .inr ⟨rfl,by omega⟩
    | loaded byte => exact .inl ⟨_,byte,rfl⟩
  rcases where_ a with ⟨u,hu,rfl⟩ | ⟨rfl,lo⟩ <;> rcases where_ b with ⟨v,hv,rfl⟩ | ⟨rfl,lo'⟩
  · by_cases eq : v = u
    · rw [eq]
    · exact False.elim ((h.sited.files _ _ hu).2.2 v eq hv)
  · exact False.elim (Nat.not_le_of_lt (h.sited.files _ _ hu).2.1 lo')
  · exact False.elim (Nat.not_le_of_lt (h.sited.files _ _ hv).2.1 lo)
  · rfl

/-- No byte in the header table, alignment gap or directory can be a
section store. In particular file_data_end itself is excluded. -/
theorem limits (src : Source r g i) : x.front ≤ i ∧ i < x.dataEnd := by
  obtain ⟨z,h⟩ := r.located
  obtain ⟨_,placed⟩ := h.placed
  have le := placed.grows
  have head : x.front ≤ z := by
    have b := h.checked.front
    rw [h.count] at b
    exact b
  have zone {j y} (b : BaldStage.Zone (x.atEnd z) j y) : x.front ≤ y ∧ y < x.dataEnd :=
    ⟨(h.sited.files _ _ b).1,Nat.lt_of_lt_of_le (h.sited.files _ _ b).2.1 le⟩
  cases src with
  | part mem init plain lt =>
    obtain ⟨_,_,_,_,b⟩ := r.part h mem init plain lt
    exact zone b
  | unloaded at_ off lt =>
    have := h.unloaded at_ off
    omega
  | loaded byte => exact zone byte

/-- For an exact multiple of eight the first symbol byte can follow the
last input byte immediately. Otherwise between one and seven bytes remain. -/
theorem splitCases (x : Output) :
    (x.base = x.dataEnd ↔ x.dataEnd % 8 = 0) ∧
    (x.dataEnd % 8 ≠ 0 → x.dataEnd < x.base ∧ x.base < x.dataEnd + 8) := by
  unfold Output.base
  omega

/-- The front and directory writers own the boundary bytes even when
there are no section writes. A plan grants neither byte to inputs. -/
theorem ends (h : x.Located z) (dir : Directory t x.base n) :
    let p := x.plan z n
    p.Owns .headers (x.front - 1) ∧ ¬p.Owns .inputs (x.front - 1) ∧
    p.Owns .tables x.base ∧ ¬p.Owns .inputs x.base := by
  have ok := (h.geometry dir).2.2
  have front : x.front = (x.plan z n).front := (h.rooms (n := n)).front
  have first : (x.plan z n).Owns .headers (x.front - 1) :=
    .inr (.inr (.inr ⟨rfl,by rw [← front]; unfold Output.front; omega⟩))
  have last : (x.plan z n).Owns .tables x.base := .inr (.inr (.inl ⟨rfl,le_rfl⟩))
  exact ⟨first,fun bad => absurd (Plan.owner ok first bad) (by decide),
    last,fun bad => absurd (Plan.owner ok last bad) (by decide)⟩

#print axioms sourceUnique
#print axioms limits
#print axioms splitCases
#print axioms ends
end DriverProductionApart
