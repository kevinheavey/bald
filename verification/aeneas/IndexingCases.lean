import PeLtoSupport

/-! Observations of the hand-off to the LTO backend. Paths are numbers here. -/
open Aeneas Aeneas.Std Result bald_pe_lto_support bald_llvm_lto_types
namespace IndexingCases

instance : Foreign Nat := ⟨Nat,ok⟩

def tuning (i : index_only.IndexOnly) : Tuning :=
  ⟨none,none,none,none,alloc.vec.Vec.new _,false,false,none,none,false,some ⟨i,true,none,none,some (7 : Nat)⟩,none⟩

/-- Import lists, the native object and the forced job count, for an ordinary link and for one that stops after indexing. -/
def handed : List (Option (Bool × Option Nat × Bool)) := [.Link,.Index].map fun i =>
  match (adapter (tuning i) true).match with
  | .ok o => some (o.emit_imports,o.native_object,o.force_multiple)
  | _ => none
def HandOrdinary := handed
def HandObject := handed
def HandQuestion : List (Option Bool) := [.Link,.List (3 : Nat)].map fun i => match (bald_pe_lto_support.index_only (tuning i)).match with
  | .ok b => some b
  | _ => none

end IndexingCases
