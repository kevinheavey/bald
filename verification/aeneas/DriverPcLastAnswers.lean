import DriverPcLastInputs
import DriverPcLastMark
import DriverPcFinalBin

/-! Compute the tests of the tail from the projected caller fields and
the MetadataLayout that came back from the marking interval. The
normal control path starts at the constructor and includes just one
call of mark_metadata_storage. -/
namespace DriverPcLast
open Aeneas Aeneas.Std
open Aeneas.Control Control_bald_layout_bin
open LinkReference.Equivalence.DriverPositiveExample
open LinkReference.Equivalence.DriverRouteEvidence.Witness (args j1)
open DriverPcFinalBin DriverPcMetadata

/-- The first any has no input on the serial no-script path. This
holds for the translated iterator for every predicate, even one that
would fail at the first call. -/
theorem noOrder {T F : Type} (f : core.ops.function.FnMut F T Bool) (v : F) :
    ∃ i, core.slice.Slice.iter (alloc.vec.Vec.new T).slice = Result.ok i ∧
      core.slice.iter.IteratorSliceIter.any f i v = Result.ok (false,i) :=
  ⟨_,rfl,emptyAny f v⟩

/-- Answer order is the order of switch operands in data_fn_bin_finish.
The three Try discriminants are read at the actual successful returns.
The callback at _1420 is unreachable for the empty vector (noOrder). -/
def answers (s : Site) (md : Metadata) (orderingEmpty fragment : Bool) : Option Answers := do
  let ps ← plans s.scripted
  guard ps.isEmpty
  let props ← propertyInputs
  let v ← linkerVersion args
  guard (orderPath orderingEmpty)
  pure [bit "_1398" md.buildId, bit "_1420" false, bit "_1450" s.relocatable,
    opt "_13.section_ordering_script" fragment, opt "_13.script" s.scripted,
    branch "_1493" planned, bit "_1538" (!s.scripted), branch "_1544" replayed,
    bit "_1566" md.attributes, branch "_1596" merged, bit "_1615" (!md.property),
    bit "_1617" props.isEmpty, bit "_1652" v]

theorem flags : site.scripted = false ∧ site.relocatable = false ∧ site.lld = false ∧
    site.buildId = false ∧ machines = [62,62] ∧
    matchesAny [".riscv.attributes",".ARM.attributes",".gnu.attributes"] = [] := by
  refine ⟨rfl,?_,?_,?_,rawFiles.2.2.1,noInputs.2.1⟩
  · simp only [site,command.2.2.1]
  · simp only [site,command.2.2.2]
  · simp only [site,command.2.1,Option.isSome_none]

theorem decisions : answers site absent true false = some (choices false false) := by
  obtain ⟨a,b,c⟩ := returnsOK
  unfold answers
  rw [flags.1,flags.2.1,emptyPlans.1,properties,version,orderOK,a,b,c]
  rfl

/-- A single certificate with the actual answers from the marked exit.
No branch assumptions about build ID, attributes, property or replay. -/
theorem flow {out rows after placements hosted md} (r : DriverPcHosts.Run PC.program out rows)
    (exit : interval site out rows = some (.marked after placements hosted md))
    (on : Bool) :
    hosted = [] ∧
    ∃ tests, answers site md true false = some tests ∧
      observe on args = some tests ∧
      accepts fn_bin_finish data_fn_bin_finish (markRows.dropLast ++ tailRows) 1022 tests = true ∧
      fields data_fn_bin_finish = some sources ∧
      (sources.drop 2)[7]? = some (.localVal "_18") ∧
      (sources.drop 2)[14]? = some (.localVal "_1377") ∧
      (sources.drop 2)[18]? = some (.localVal "_947") := by
  obtain ⟨_,_,empty,rfl,_⟩ := unchanged r exit
  exact ⟨empty,_,decisions,observations on,markThroughReturn,returnSlots,rfl,rfl,rfl⟩

#print axioms noOrder
#print axioms flags
#print axioms decisions
#print axioms flow
end DriverPcLast
