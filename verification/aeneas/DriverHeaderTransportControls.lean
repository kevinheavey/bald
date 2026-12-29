import DriverHeaderTransport

/-! Negative controls on the constructor execution, including a stale
segment vector with the right cardinality. -/
namespace DriverHeaderTransport.Controls
open DriverTypedHeader

private def incoming : Source Nat Nat Nat Nat :=
  ⟨[7,8,9], [2,0], 42, 0, [11,12,13], 2048, 128, 0, 4, 0, false, false⟩

private def updated := [11,22,13]
private def actual := result incoming true (some 0) updated
private def accepts := Joined incoming true (some (4096,updated))

theorem controls :
    accepts actual ∧
    ¬ accepts { actual with segments := incoming.segments } ∧
    ¬ accepts { actual with segments := updated.reverse } ∧
    ¬ accepts { actual with order := [0,2] } ∧
    ¬ accepts { actual with sections := [9,8,7] } ∧
    ¬ accepts { actual with phnum := 3 } ∧
    ¬ accepts { actual with metadata := 43 } ∧
    ¬ accepts { actual with stack := none } := by
  have test (x) : accepts x ↔ x = actual := joined_iff incoming true (last := updated) rfl x
  simp [test, actual, result, incoming, updated]

theorem failedPage (p : Source S I G M) (arch : A) (x : Fields A S I G M) :
    ¬ Joined p arch none x := by
  unfold Joined DriverHeaderJoin.run
  rw [DriverHeaderJoin.constructor]
  change ¬ (borrow p.segments arch none (p.segments.map .segment) 4096 false (.arch arch)).bind
    (fun r => DriverHeaderJoin.output (DriverHeaderJoin.inputs (prepare p) (.arch arch) (some 0))
      DriverHeaderJoin.origins (DriverHeaderJoin.image 7) r.1 r.2) = some (encode x)
  simp [borrow]

#print axioms controls
#print axioms failedPage
end DriverHeaderTransport.Controls
