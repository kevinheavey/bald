import DriverDriveMember
import DriverProductionParseCases

/-! Nonvacuity at the parser boundary. Use the Probe that needs the
alignment retry and put its actual result before an arbitrary suffix. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace LinkReference.Equivalence.DriverDriveMember
open bald_input_parse bald_input_parse.Sample DriverProductionParse

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem retry (wide : System.Platform.numBits = 64) (par)
    (tail : List (bald_input_types.ObjectFile (σ := World))) :
    ∃ (d : Slice Std.U8) (a : bald_input_types.ObjectFile (σ := World)),
      object_file (σ := World) par storage (toStr "retry.o") d
        { lld := false, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none } =
          ok (.Ok (some a)) ∧
      DriverFreshExits.plain (bytes d.val) ∧ a.e_machine.val = 62 ∧
      Mir.execute (ε := Unit) Mir.append Mir.callback
        (fun o => (o.e_machine.val,o.big_endian)) (a::tail) (a::tail) =
        some (.ok (),a::tail) := by
  obtain ⟨d,a,eq,run,_⟩ := repaired_control wide par
  have read := prefix_controls.2.2.2.1
  rw [← eq] at read
  have word := machine layouts rfl read run
  have fresh : DriverFreshExits.plain (bytes d.val) := by
    rw [eq]
    unfold DriverFreshExits.plain
    decide +kernel
  exact ⟨d,a,run,fresh,word,Mir.unchanged _ _ _ _ word⟩

/-- The parsed projection and unchanged Aux result hold together even
with a failing fallback. Other fields of the output object are arbitrary. -/
theorem projected {τ : Type} [bald_output_apply_types.Foreign τ]
    (wide : System.Platform.numBits = 64) (par : bald_par.Par)
    (base : BaldStage.Parsed τ) (s : DriverDriveSites.Aux Unit Unit) :
    ∃ b u, DriverFreshExits.plain b ∧ ParsedBy World b u ∧
      (project {s with member := fun _ => .error ()}
        (fun _ => [⟨"a.o",b,u⟩])).member () = .ok () := by
  obtain ⟨d,a,run,fresh,_,_⟩ := retry wide par []
  let u : BaldStage.Parsed τ := {base with file := {base.file with
    data := d, e_machine := a.e_machine, big_endian := a.big_endian}}
  have parsed : ParsedBy World (bytes d.val) u :=
    ⟨par,storage,{ lld := false, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none },
      toStr "retry.o",d,a,rfl,rfl,run,rfl,rfl⟩
  let raw : Unit → DriverProductionRoot.Inputs (BaldStage.Parsed τ) := fun _ =>
    [⟨"a.o",bytes d.val,u⟩]
  refine ⟨_,u,fresh,parsed,?_⟩
  exact (returned {s with member := fun _ => .error ()} raw (g := ())
    (first := ⟨"a.o",bytes d.val,u⟩) (rest := []) rfl (firstMachine layouts fresh parsed)).2.1

#print axioms projected
#print axioms retry
end LinkReference.Equivalence.DriverDriveMember
