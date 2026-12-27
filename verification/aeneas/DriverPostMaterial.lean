import SymbolInsertionNames

/-! The real derived default and early return. The storage test,
resolution scan and slow path can all fail or diverge. -/
open Aeneas Aeneas.Std Result bald_symbol_insertion_names
namespace DriverPostMaterial
variable {σ : Type} [Foreign σ]

def initial : Insertions (σ := σ) :=
  ⟨.from [] (by simp), .from [] (by simp), .from [] (by simp)⟩

theorem empty :
    Insertions.Insts.CoreDefaultDefault.default = ok (initial (σ := σ)) ∧
    (initial (σ := σ)).parts.val = [] ∧ (initial (σ := σ)).deferred.val = [] :=
  ⟨by simp [Insertions.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, initial],rfl,rfl⟩

theorem unchanged [Calls σ] (self : Insertions (σ := σ))
    (parts : self.parts.val = []) (pending : self.deferred.val = [])
    (par : bald_par.Par (σ := σ)) (storage : bald_input_storage.LinkStorage (σ := σ))
    (dsos : Slice (bald_dynamic.SharedObject (σ := σ)))
    (files : Slice (bald_input_types.ObjectFile (σ := σ)))
    (r : bald_resolve_types.Resolution (σ := σ)) :
    deferred.Insertions.materialize_for_link self par storage dsos files r = ok self := by
  simp [deferred.Insertions.materialize_for_link, alloc.vec.Vec.is_empty,
    alloc.vec.Vec.length, parts, pending]

#print axioms empty
#print axioms unchanged
end DriverPostMaterial
