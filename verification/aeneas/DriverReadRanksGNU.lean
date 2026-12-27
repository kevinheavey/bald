import DriverReadRanksGroups
import DriverReadRanksIndexed

/-! Specialize the foreign calls to ObjectModel. Expose the scheduled
drain, stamped reads and shared name lookup in one result. This is the
pre-load-order state of the direct groups. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace LinkReference.Equivalence.DriverReadRanks
open DriverProductionRoot DriverProductionRoot.Bald Scheduler DriverGnuDomain
open DirectInputOrder (Index)

variable {τ ρ : Type} [bald_output_apply_types.Foreign τ] [bald_input_rank.Foreign ρ]
  (c : Context Sample.World τ) (settings : LinkReference.Command.State → BaldStage.Settings)
  (i : BaldStage.Inner) (tail : LinkRoutes.Calls (Types i τ))
  {disk : CoreLink.Files} {paths : List String} {strip : Bool}

theorem gnu (wide : System.Platform.numBits = 64) (gnuMode : c.storage.parse.lld.1 = false)
    (raw : Domain disk (argv strip paths)) (ready : DriverReadJoin.Ready disk paths)
    (xs : Groups.InputsOf ρ) (args : List.Forall₂ Groups.ordinary xs.val paths)
    (time : Index paths → Time) (serial : Bool) (sizes : Index paths → Nat)
    {writes n panic} (run : Run (jobs (priority serial sizes)) writes n panic)
    (join : Joined (jobs (priority serial sizes)).length n panic) :
    ∃ rs us keys, Ordered c settings i tail disk strip paths xs rs us ∧
      KeysOf (σ := Sample.World) c.storage keys ∧
      BaldStage.Tabled (lookOf keys) (us.map Raw.object) (us.map Raw.bytes) ∧
      us.map (fun x => x.object.file.origin.rank.val) =
        (List.range paths.length).map (fun j => 1024 * (j + 1)) ∧
      ∃ size : rs.length = paths.length,
        drain (fun j => some (Groups.indexed xs args.length_eq rs size (call c disk time) j))
          writes = some ((us.map (Except.ok (ε := Unit))).map some) := by
  have := Sample.quiet
  have := Sample.quiet_tables
  have := Sample.quiet_classes
  have laws : DriverReadJoin.Contracts (reader c []) :=
    ⟨wide,gnuMode,Sample.layouts,Sample.relas,Sample.ids,Sample.blames wide⟩
  obtain ⟨rs,us,done,size,drained,_⟩ := groups c settings i tail laws raw ready xs args time
    run join (fun _ _ => .error ())
  obtain ⟨keys,hash,ids⟩ := tabled wide raw done
  exact ⟨rs,us,keys,done,hash,ids,rankList _ _ _ _ done,size,drained⟩

#print axioms gnu
end LinkReference.Equivalence.DriverReadRanks
