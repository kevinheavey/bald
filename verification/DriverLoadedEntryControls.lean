import DriverLoadedEntry

/-! The two workers return identical paths and bytes. Check the actual
prepareLoaded result, including negative cases where the materializer
succeeds and returns two in-range indices. -/
namespace LinkReference.Equivalence.DriverLoadedEntry.Controls
open DriverProductionRoot DriverEagerPopulation

private def rows : Inputs Nat :=
  [⟨"a.o",⟨#[7]⟩,1024⟩,⟨"a.o",⟨#[7]⟩,2048⟩]

private def callbacks (files indices : List Nat) : Calls Nat where
  select := fun xs => some { live := allLive xs }
  writeExtractionReports := fun _ _ => some []
  commandLineOK := true
  traceReturns := fun _ _ => true
  materializePreIndexed := fun _ _ _ => some ⟨files,[],indices,[]⟩

private def observed (files indices : List Nat) :=
  (prepareLoaded (callbacks files indices) (rows.map Raw.object)).map
    fun pop => pop.files.zip pop.fileIndices

theorem samePath :
    rows.map Raw.path = ["a.o","a.o"] ∧ rows.map Raw.bytes = [⟨#[7]⟩,⟨#[7]⟩] ∧
    observed [1024,2048] [0,1] = some [(1024,0),(2048,1)] :=
  ⟨rfl,rfl,rfl⟩

theorem wrongOccurrence :
    observed [2048,1024] [0,1] = some [(2048,0),(1024,1)] ∧
    observed [1024,1024] [0,1] = some [(1024,0),(1024,1)] ∧
    observed [1024,2048] [1,0] = some [(1024,1),(2048,0)] ∧
    observed [1024,2048] [0,0] = some [(1024,0),(2048,0)] ∧
    ∀ pair ∈ [([2048,1024],[0,1]),([1024,1024],[0,1]),([1024,2048],[1,0]),([1024,2048],[0,0])],
      observed pair.1 pair.2 ≠ some [(1024,0),(2048,1)] := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro pair mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms samePath
#print axioms wrongOccurrence
end LinkReference.Equivalence.DriverLoadedEntry.Controls
