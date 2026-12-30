import IndexingOnly

/-! A link that stops after ThinLTO indexing, with a list of modules, import lists and a native object, for which the assumption about paths
holds. Paths are numbers here. -/
open Aeneas Aeneas.Std Result bald_pe_lto_support bald_llvm_lto_types
namespace IndexingExample

instance : Foreign Nat := ⟨Nat,ok⟩

def tuning (i : index_only.IndexOnly) : Tuning :=
  ⟨none,none,none,none,alloc.vec.Vec.new _,false,false,none,none,false,some ⟨i,true,none,none,some (7 : Nat)⟩,none⟩

/-- **The backend gets the object and writes import lists** if the link stops, and neither if it goes on. -/
theorem handed : ∃ stops goes, adapter (tuning (.List (3 : Nat))) true = ok stops ∧ stops.emit_imports = true ∧ stops.native_object = some (7 : Nat) ∧
    adapter (tuning .Link) true = ok goes ∧ goes.emit_imports = false ∧ goes.native_object = none := by
  obtain ⟨s,_,run,_,_,_,_,is⟩ := IndexingOnly.adapter_exact (tuning (.List (3 : Nat))) true (fun _ => rfl)
  obtain ⟨g,_,run',_,_,_,_,is'⟩ := IndexingOnly.adapter_exact (tuning .Link) true (fun _ => rfl)
  exact ⟨s,g,run,by rw [is]; rfl,by rw [is]; rfl,run',by rw [is']; rfl,by rw [is']; rfl⟩

#print axioms handed
end IndexingExample
