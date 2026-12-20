import WasmSequence

/-! Express success without machine wrapping. Compare a whole placement
with sequential, minimally aligned allocations, irrespective of order. -/
open Aeneas Aeneas.Std Result memory
namespace Wasm.Room

def layout (start : Nat) : List Count → Nat × List Count
  | [] => (start,[])
  | (p,n)::xs =>
    let base := aligned start p
    let rest := layout (base + n) xs
    (rest.1,(base,n)::rest.2)

def within (slots : List Count) : Prop :=
  ∀ x ∈ slots, x.1 < 64 ∧ x.2 < 2^32

theorem grows (start : Nat) (xs : List Count) : start ≤ (layout start xs).1 := by
  induction xs generalizing start with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    exact Nat.le_trans (after start p) (Nat.le_trans (Nat.le_add_right _ n) (ih _))

theorem minimal (start p : Nat) :
    start ≤ aligned start p ∧ 2^p ∣ aligned start p ∧
      ∀ y, 2^p ∣ y → start ≤ y → aligned start p ≤ y :=
  UScalar.roundUp_spec _ _ (by positivity)

private theorem possible (start : Nat) (xs : List Count) (small : start < 2^64)
    (bounds : within xs) :
    ((execute start xs).1 = .Ok () ↔ (layout start xs).1 < 2^64) ∧
    ((execute start xs).1 = .Ok () → (execute start xs).2 = layout start xs) := by
  induction xs generalizing start with
  | nil => simpa [execute,layout] using small
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    obtain ⟨width,size⟩ := bounds (p,n) (List.mem_cons_self ..)
    change p < 64 at width
    change n < 2^32 at size
    have later : within xs := fun x h => bounds x (List.mem_cons_of_mem _ h)
    have minEnd := grows (aligned start p + n) xs
    have power : p % 2^32 = p := Nat.mod_eq_of_lt (by omega)
    simp only [execute,layout,allocate,power,ite_eq_right (not_le.mpr size),
      ite_eq_right (not_le.mpr width)]
    by_cases high : 2^64 ≤ aligned start p
    · have no : ¬ (layout (aligned start p + n) xs).1 < 2^64 := by omega
      simp only [ite_eq_left high,noRoom]
      simp [show ¬ (layout (aligned start p + n) xs).1 < 18446744073709551616 from no]
    by_cases over : 2^64 ≤ aligned start p + n
    · have no : ¬ (layout (aligned start p + n) xs).1 < 2^64 := by omega
      simp only [ite_eq_right high,ite_eq_left over,endTooHigh]
      simp [show ¬ (layout (aligned start p + n) xs).1 < 18446744073709551616 from no]
    obtain ⟨fits,exactly⟩ := ih _ (lt_of_not_ge over) later
    simp only [ite_eq_right high,ite_eq_right over]
    refine ⟨fits,fun ok => ?_⟩
    have same := exactly ok
    simp [same]

/-- No length bound beyond the Rust slice type. This includes either
ordering of two declarations after combining competing maxima. -/
theorem ranges (s : Slice Slot) (start : Std.U64)
    (bounds : within (s.val.map quantities)) :
    visit s start ⦃ r =>
      let expected := layout start.val (s.val.map quantities)
      (r.1 = .Ok () ↔ expected.1 < 2^64) ∧
      (r.1 = .Ok () → (r.2.2.val,r.2.1.val.map quantities) = expected) ⦄ := by
  obtain ⟨⟨r,out,pos⟩,run,e⟩ := result (allSlots s start)
  have proof := possible _ _ (bounded start) bounds
  rw [← e] at proof
  rw [run,WP.spec_ok]
  exact proof

#print axioms ranges
#print axioms minimal
end Wasm.Room
