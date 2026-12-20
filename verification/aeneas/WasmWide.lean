import WasmLayout

/-! Single common symbol with any 64-bit size. The section limit is
independent of whether the requested range fits in linear memory. -/
open Aeneas Aeneas.Std Result memory
namespace Wasm.Room

theorem wide (s : Slice Slot) (start p n : Std.U64) (input : s.val = [(p,n)])
    (power : p.val < 64) :
    visit s start ⦃ r =>
      let base := aligned start.val p.val
      (r.1 = .Ok () ↔ n.val < 2^32 ∧ base + n.val < 2^64) ∧
      (r.1 = .Ok () → r.2.2.val = base + n.val ∧
        r.2.1.val.map quantities = [(base,n.val)]) ∧
      (2^32 ≤ n.val → r.1 = tooLarge ∧ r.2.2 = start ∧ r.2.1.val = s.val) ⦄ := by
  by_cases large : 4294967296 ≤ n.val
  · obtain ⟨⟨r,out,pos⟩,run,e⟩ := result (allSlots s start)
    simp [input,quantities,execute,allocate,large,tooLarge] at e
    obtain ⟨hr,hpos,hs⟩ := e
    have kept : out.val = [(p,n)] := by
      rcases hs with ⟨a,b,same,ha,hb⟩
      have ha := UScalar.eq_of_val_eq ha
      have hb := UScalar.eq_of_val_eq hb
      rw [same,ha,hb]
    rw [run,WP.spec_ok]
    have posEq := UScalar.eq_of_val_eq hpos
    simp [hr,tooLarge,posEq,kept,input,not_lt.mpr large]
  have bounds : within (s.val.map quantities) := by
    simp [within,input,quantities,power,lt_of_not_ge large]
  obtain ⟨⟨r,out,pos⟩,run,e⟩ := result (ranges s start bounds)
  rw [run,WP.spec_ok]
  simpa [input,quantities,layout,large,lt_of_not_ge large] using e

#print axioms wide
end Wasm.Room
