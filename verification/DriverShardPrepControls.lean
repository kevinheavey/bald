import DriverShardPrep

/-! Fail closed before the join, and distinguish the two f occurrences
even when all three nonlocals hash to one bucket. -/
namespace LinkReference.Equivalence.DriverShardPrep.Controls
open DriverPositiveExample
open SystemExample (b)
variable {T : LinkRoutes.Types} {W : Type} (a : Gathering T W)
  {u v : T.Object} {x : T.Settings} {route : String → Nat}

theorem wrongMetadata (bad : valid (a.header u) = false) :
    gather a x [u,v] = none := by
  simp [gather,bad,guard]

theorem lostProvider (lost : a.worker x (1,v) = none) :
    gather a x [u,v] = none := by
  have order : [u,v].indexed = [(0,u),(1,v)] := rfl
  cases hu : a.worker x (0,u) <;>
    simp [gather,order,List.mapM_cons,lost,hu,guard] <;> split <;> rfl

theorem limits :
    valid ⟨3,1,10,[6]⟩ = false ∧
    valid ⟨2^32,2^32,0,[]⟩ = false ∧
    valid ⟨2,1,2^31,[2147483647]⟩ = false ∧
    valid ⟨2,1,2^31,[2147483646]⟩ = true := by decide

theorem collision (left : FileRun a x route 0 u PC.a 1)
    (right : FileRun a x route 1 v b 1)
    (same : route "_start" = route "f") :
    ∃ z, gather a x [u,v] = some z ∧
      a.rows z (route "f") = [[some 1,some 2],[some 1]] ∧
      ∀ s, s < 16 → s ≠ route "f" → a.rows z s = [[],[]] := by
  obtain ⟨z,ok,rows⟩ := pair a left right
  refine ⟨z,ok,?_,?_⟩
  · rw [rows _ (homes a left).2]
    simp [expected,same]
  · intro s hs ne
    rw [rows s hs]
    simp [expected,same,Ne.symm ne]

theorem missingUse (left : FileRun a x route 0 u PC.a 1)
    (right : FileRun a x route 1 v b 1) {z}
    (ok : gather a x [u,v] = some z) :
    a.rows z (route "f") ≠ [[],[some 1]] := by
  obtain ⟨other,ret,rows⟩ := pair a left right
  cases Option.some.inj (ok.symm.trans ret)
  rw [rows _ (homes a left).2]
  simp [expected]

#print axioms wrongMetadata
#print axioms lostProvider
#print axioms limits
#print axioms collision
#print axioms missingUse
end LinkReference.Equivalence.DriverShardPrep.Controls
