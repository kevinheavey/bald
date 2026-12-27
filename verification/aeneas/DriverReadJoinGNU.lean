import DriverReadJoinBatch

/-! Obtain the operand sequence from the reference GNU interpreter. The
projection of the interpreted state into Bald settings is explicit. -/
open Aeneas Aeneas.Std ParseReturns bald_input_parse
namespace LinkReference.Equivalence.DriverReadJoin
open DriverProductionRoot.Bald DriverGnuDomain
open DriverStripParity (item state)
open LinkReference.Command (State)

def operand : ScriptSource.Item → Option String
  | .input (.file p _) => some p
  | _ => none

def command (settings : State → BaldStage.Settings) : Command := fun invocation disk args =>
  match (invocation.interpret args : CoreLink.Snapshot _).run disk with
  | .error _ => none
  | .ok s => (s.job.inputs.mapM operand).map (settings s,·)

variable {disk : CoreLink.Files} {strip : Bool} {paths : List String}
  (settings : State → BaldStage.Settings)

theorem interpreted (domain : Domain disk (argv strip paths)) :
    command settings inv disk (argv strip paths) = some (settings (state strip paths),paths) := by
  have operands (ps : List String) : (ps.map item).mapM operand = some ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih => rw [List.map_cons,List.mapM_cons,ih]; rfl
  unfold command
  rw [DriverStripParity.parsed domain]
  change ((paths.map item).mapM operand).map (settings (state strip paths),·) = _
  rw [operands]; rfl

theorem gnu {σ τ : Type} [Foreign σ] [bald_output_apply_types.Foreign τ] [Calls σ]
    [Quiet σ] [QuietTables σ] [QuietClasses σ] (r : Reader σ τ) (laws : Contracts r)
    (i : BaldStage.Inner) (tail : LinkRoutes.Calls (Types i τ))
    (domain : Domain disk (argv strip paths)) (ready : Ready disk paths) :
    Success r (command settings) i tail disk strip paths (settings (state strip paths)) :=
  joined r _ i laws tail (interpreted settings domain) ready

#print axioms interpreted
#print axioms gnu
end LinkReference.Equivalence.DriverReadJoin
