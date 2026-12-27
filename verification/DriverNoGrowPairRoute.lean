import DriverNoGrowPair
import DriverRouteEvidenceWitness
import DriverAuditExcused
import DriverNoSlotPC

/-! Test the route fixture's keep-all branch against the actual decoded
PC32 inputs. Its calls are a model. No Rust selection or output is inferred. -/
namespace LinkReference.Equivalence.DriverNoGrowPair
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample.PC (a first files program bfd places inputs fate)
open SystemExample (b)
open DriverRouteEvidence.Witness (args stages types o1)
open LinkShared (second)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev Run := LinkRoutes.Program types.types

def pair : Run := ⟨(),[first,second],(),fun _ _ => true⟩

theorem run : (driven stages).select files args = some pair := by kernel_rfl

/-- On every real input slot the fixture agrees with the complement of
the COMDAT losses computed during resolution, including metadata. -/
theorem live {x : Run} (ok : (driven stages).select files args = some x)
    (f n : Nat) (place : Live.Place program.link.source f n) :
    x.live f n = !program.link.source.dropped[f]!.contains n := by
  rw [Option.some.inj (ok.symm.trans run),undropped f n place]
  rfl

/-- The route marks metadata too. Restrict the mask to the input positions
whose headers request allocation. -/
def marks (x : Run) (os : Array ObjectFile) (s : Section) : Bool :=
  x.live s.1 s.2 && (allocated os).contains s

theorem exact_marks {x : Run} (ok : (driven stages).select files args = some x)
    (s : Section) : marks x #[a,b] s = true ↔ s ∈ program.sections := by
  obtain ⟨f,n⟩ := s
  rw [survives]
  simp only [marks,Bool.and_eq_true,List.contains_iff_mem]
  refine ⟨And.right,fun mem => ⟨?_,mem⟩⟩
  rw [← objects,mem_allocated] at mem
  rw [live ok f n mem.1,undropped f n mem.1]
  rfl

/-- Read the two byte arrays in the returned order. The knowledge relation
mentions the mask and headers, without assuming which atoms survived. -/
noncomputable def model : Meanings Run types.Slots (types.Sections × types.Addresses) where
  invocation := .driver "ld.bfd"
  on fs argv := fs = files ∧ argv = args
  knows x p kept :=
    x.files = [first,second] ∧
    ObjectFile.read "a.o" first = .ok a ∧ ObjectFile.read "b.o" second = .ok b ∧
    Chosen.choose o1 inputs (System.named inputs fate.link) = .ok p ∧
    p.link.source.files = #[a,b] ∧ kept = marks x #[a,b]
  slots _ := {}
  changes _ := DriverNoSlotPC.unchanged
  places _ _ := places

theorem linked : Linked model files args program := by
  refine ⟨⟨rfl,rfl⟩,bfd.1,?_⟩
  change (referenceFor (.driver "ld.bfd") files args).isSome = true
  rw [bfd.2.1]
  rfl

theorem chose : Chose model files args program [] (marks pair #[a,b]) pair := by
  refine ⟨linked,rfl,?_⟩
  have same := selection.unchanged {} plain
  rw [selection.extra] at same
  rw [same]
  exact ⟨rfl,DriverPositiveExample.PC.read_a,SystemExample.read_b,choice,objects,rfl⟩

theorem claim : SelectClaim (driven stages) model := by
  constructor
  · rintro fs argv p x ⟨⟨rfl,rfl⟩,ask,_⟩ ok
    rw [DriverAuditExcused.uniqueSelection ask bfd.1,Option.some.inj (ok.symm.trans run)]
    exact ⟨_,_,chose⟩
  · rintro fs argv p ⟨⟨rfl,rfl⟩,_,_⟩
    left
    rw [run]
    rfl

/-- Both ends of the cross-file use are kept. The adjacent relocation
table is marked by keepAll but has no allocated contribution. -/
theorem controls :
    ¬ Excused program ∧ marks pair #[a,b] (0,1) = true ∧ marks pair #[a,b] (1,1) = true ∧
    pair.live 0 2 = true ∧ (0,2) ∉ program.sections ∧
    program.link.place (program.link.key 0 2) = .inside 1 1 0 ∧
    Ready (driven stages) model files args program [] (marks pair #[a,b]) pair () ((),()) := by
  refine ⟨bfd.2.2,?_,?_,rfl,?_,DriverPositiveExample.PC.crossFile.2.1,chose,rfl,?_,rfl⟩
  · rw [exact_marks run,survives,positions]; simp
  · rw [exact_marks run,survives,positions]; simp
  · rw [survives,positions]; decide
  · apply DriverNoSlotPC.noSlots
    kernel_rfl

#print axioms exact_marks
#print axioms claim
#print axioms controls
end LinkReference.Equivalence.DriverNoGrowPair
