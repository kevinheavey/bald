import RelrComparison

/-!
Changing a contribution can move it behind a previously later one.
The two executables can still have the same observations in source order.
A manifest supplies the fields in source order, without trusting an inverse
permutation from the linker or a second association of addresses to fields.
-/
namespace Relr.Elf

open Mixed

def physical (fs : List Field) :=
  fs.mergeSort fun x y => decide (x.site ≤ y.site)

def auditSource (b : ByteArray) (fs : List Field) (present strict : Bool) (anchor : Nat) :
    Except String (Parsed × List Observation) :=
  match audit b (physical fs) present strict anchor with
  | .error reason => .error reason
  | .ok (e, _) => .ok (e, signature e.width anchor fs)

/-- Source-order observations reflect the same physical load, for all
biases and schedules. No premise fixes the order in which fields land. -/
theorem source_sound {b : ByteArray} {fs : List Field} {present strict : Bool}
    {anchor : Nat} {e : Parsed} {out : List Observation}
    (accepted : auditSource b fs present strict anchor = .ok (e, out)) :
    parse b = .ok e ∧ ∀ bias ops, ops.Perm e.ops →
      Result b e (normalize e.width (physical fs)) bias ops ∧
      loaded b e bias ops = loaded b e bias e.ops ∧
      observe b e anchor bias ops (fs.map Field.site) = out := by
  unfold auditSource at accepted
  cases ha : audit b (physical fs) present strict anchor with
  | error reason => rw [ha] at accepted; contradiction
  | ok pair =>
    obtain ⟨img, vals⟩ := pair
    simp only [ha] at accepted
    cases accepted
    obtain ⟨parsed, good⟩ := audit_sound ha
    refine ⟨parsed, fun bias ops perm => ?_⟩
    obtain ⟨results, same, actual⟩ := good bias ops perm
    refine ⟨results, same, ?_⟩
    have sig : vals = signature e.width anchor (physical fs) := by
      unfold audit at ha
      simp only [parsed] at ha
      split at ha
      · cases ha; rfl
      · contradiction
    rw [sig] at actual
    simp only [observe, signature, List.map_map] at actual ⊢
    have order : (physical fs).Perm fs := List.mergeSort_perm _ _
    exact List.map_congr_left fun f hf => List.map_inj_left.mp actual f (order.mem_iff.mpr hf)

/-- Compare the same source slots across layouts without assuming
equal link addresses, the same relative order or the same load bias. -/
theorem source_equivalent {b c : ByteArray} {e d : Parsed} {fs gs : List Field}
    {p q s t : Bool} {a z : Nat} {x y : List Observation}
    (left : auditSource b fs p s a = .ok (e, x))
    (right : auditSource c gs q t z = .ok (d, y))
    (bias₁ bias₂ : Nat) {xs ys : List Action} (hx : xs.Perm e.ops) (hy : ys.Perm d.ops) :
    observe b e a bias₁ xs (fs.map Field.site) = observe c d z bias₂ ys (gs.map Field.site) ↔
      x = y := by
  rw [((source_sound left).2 _ _ hx).2.2, ((source_sound right).2 _ _ hy).2.2]

end Relr.Elf
