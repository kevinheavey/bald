import DriverBoundPairRows
import DriverPCNumberExamples
import DriverReadJoinSnapshots

/-! Both GNU command lines reach the PC32 caller and provider. The
system selection and static decoder agree on the two concrete owners.
The walk conclusion concerns input liveness, before winner publication. -/
open Aeneas Aeneas.Std bald_input_parse ParseReturns
namespace LinkReference.Equivalence.DriverBoundPair
open DriverBindTables
open DriverProductionCarry (Kept)
open DriverReadJoin (Reader Contracts sampleReader)
open DriverPositiveExample.PC (files program)
open DriverGnuDomain (inv argv)
open DriverPCNumber.Examples (pc32 code)
open LinkObjects (key fromSymbol)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Match the actual global of the system program and the definition
of the static decode to the same live input row. -/
structure Owner {σ : Type} [Foreign σ] (us : Slice (Object σ))
    (j n : Nat) (s : Relr.Elf.Objects.Symbol) : Prop where
  spelling : program.link.name (program.link.key 0 j) = CoreLink.ofLetters s.name
  owner : program.link.source.globals[program.link.key 0 j]!.owner = .regular n 1
  winner : LinkResolve.lookup decoded.1 (key s.name) = some (fromSymbol n 1 s)
  retained : Retained us n s

structure Positive {σ : Type} [Foreign σ] (us : Slice (Object σ)) : Prop where
  source : program.atoms[0]? = some ⟨0,code⟩
  use : code.relocs[0]? = some pc32
  target : program.link.place (program.link.key 0 pc32.symbol) = .inside 1 1 0
  start : Owner us 1 0 entry
  bound : Owner us pc32.symbol 1 provider

theorem positive {σ : Type} [Foreign σ] {us : Slice (Object σ)}
    (a : Retained us 0 entry) (b : Retained us 1 provider) : Positive us := by
  obtain ⟨_,_,_,_,_,_,_,_,src,_,use,_,_,place⟩ := DriverPCNumber.Examples.livePair
  exact ⟨src,use,place,⟨by kernel_rfl,by kernel_rfl,facts.2.2.2.1,a⟩,
    ⟨by kernel_rfl,by kernel_rfl,facts.2.2.2.2,b⟩⟩

section
variable {σ : Type} [Foreign σ] [Calls σ]
  (r : Reader σ (Kept σ)) (settings : LinkReference.Command.State → BaldStage.Settings)
  (i : BaldStage.Inner) (tail : LinkRoutes.Calls ((inner i).types (Kept σ)))

structure Reached (strip : Bool) (us : Slice (Object σ)) : Prop where
  asked : AsksSystemFor inv files (argv strip paths) program
  joined : Joined r settings i tail files strip paths us
  decode : LinkObjects.decodeWith (program.link.source.files.toList.map (·.bytes)) []
    (DriverStripParity.state strip paths).job.options .reference = .ok decoded
  leaves : bald_resolve_walk.Leaves decoded.1 decoded.2.1 []
  placed : ∀ d ∈ selected decoded, ¬BaldStage.Unplaced decoded.1 decoded.2.1 d
  pair : Positive us

/-- Contents may be arbitrary. No conditions on shard visits, summary
bits, parser success, decoded values or owners are required. -/
theorem reached [Quiet σ] [QuietTables σ] [QuietClasses σ] (laws : Contracts r)
    (strip : Bool) (on : bald_resolve_walk.Contents) :
    ∃ us, Reached r settings i tail strip us := by
  obtain ⟨domain,asked⟩ := commands strip
  obtain ⟨us,h⟩ := gnu r settings i tail laws domain (DriverReadJoin.ready .caller)
  obtain ⟨leaves,placed,a,b⟩ := definitions h on
  refine ⟨us,asked,h,?_,leaves,placed,positive a b⟩
  rw [bytes,(sameOptions strip).1,decodes]

end

variable (settings : LinkReference.Command.State → BaldStage.Settings) (i : BaldStage.Inner)

/-- Instantiate the reader contracts on the existing checked world. -/
theorem sample (wide : System.Platform.numBits = 64) (par : bald_par.Par)
    (origin : Nat → bald_output_apply_types.bald_input_origin.Origin →
      bald_output_apply_types.bald_input_origin.Origin)
    (finish : LinkRoutes.Calls ((inner i).types (Kept Sample.World)))
    (strip : Bool) (on : bald_resolve_walk.Contents) :
    ∃ us, Reached (sampleReader par origin) settings i finish strip us := by
  have := Sample.quiet
  have := Sample.quiet_tables
  have := Sample.quiet_classes
  exact reached _ settings i finish (DriverReadJoin.contracts wide par origin) strip on

#print axioms positive
#print axioms reached
#print axioms sample
end LinkReference.Equivalence.DriverBoundPair
