import DriverOrderedLoad

/-! Repeated bytes do not identify an occurrence. Check both projections
against *any* successful return, including when the parser shares an object. -/
namespace LinkReference.Equivalence.DriverOrderedLoad.Controls
open DriverProductionObserve DriverProductionRoot
open DriverCallerSelection (eagerFront)
open DriverEagerPopulation (Fresh)
set_option maxRecDepth 16384

variable {T : LinkRoutes.Types} {ε G R D L : Type}
  {r : Native T ε G (DriverEagerPopulation.Prepared T.Object) R D L}
  {raw : G → Inputs T.Object} {fs : CoreLink.Files} {x : T.Settings} {g : G}
  {command : CoreLink.Files → List String → Option (T.Settings × List String)}
  {parse : T.Settings → Nat → String → ByteArray → Option T.Object}
  {stamp : Nat → T.Object → T.Object}
  {c : G → DriverEagerPopulation.Calls T.Object} {unsupported : ε}

theorem repeated
    (h : Workers r raw (eagerFront command parse stamp) fs x .repeated g)
    (ready : ∀ a b, parse x 0 "a.o" LinkShared.second = some a →
      parse x 1 "b.o" LinkShared.second = some b → Fresh (c g) [stamp 0 a,stamp 1 b]) :
    ∃ a b p, parse x 0 "a.o" LinkShared.second = some a ∧
      parse x 1 "b.o" LinkShared.second = some b ∧
      (eagerSites r raw c unsupported).load g = .ok p ∧
      p.files.zip p.fileIndices = [(stamp 0 a,0),(stamp 1 b,1)] ∧
      ∀ q, (eagerSites r raw c unsupported).load g = .ok q →
        q.fileIndices ≠ [1,0] ∧ q.fileIndices ≠ [0,0] ∧
        (stamp 0 a ≠ stamp 1 b → q.files ≠ [stamp 1 b,stamp 0 a]) := by
  obtain ⟨p,a,b,one,two,_,load,_,files,ids⟩ :=
    ordered (unsupported := unsupported) h ready
  refine ⟨a,b,p,one,two,load,by rw [files,ids]; rfl,?_⟩
  intro q eq
  cases Except.ok.inj (load.symm.trans eq)
  rw [ids,files]
  exact ⟨by decide,by decide,fun distinct rev => distinct (List.cons.inj rev).1⟩

theorem shared
    (h : Workers r raw (eagerFront command parse stamp) fs x .repeated g)
    {a : T.Object} (one : parse x 0 "a.o" LinkShared.second = some a)
    (two : parse x 1 "b.o" LinkShared.second = some a)
    (ready : Fresh (c g) [stamp 0 a,stamp 1 a]) :
    ∃ p, (eagerSites r raw c unsupported).load g = .ok p ∧
      p.files.zip p.fileIndices = [(stamp 0 a,0),(stamp 1 a,1)] := by
  obtain ⟨u,v,p,left,right,load,order,_⟩ := repeated (c := c) (unsupported := unsupported) h
    (by
      intro u v hu hv
      cases Option.some.inj (one.symm.trans hu)
      cases Option.some.inj (two.symm.trans hv)
      exact ready)
  cases Option.some.inj (one.symm.trans left)
  cases Option.some.inj (two.symm.trans right)
  exact ⟨p,load,order⟩

#print axioms repeated
#print axioms shared
end LinkReference.Equivalence.DriverOrderedLoad.Controls
