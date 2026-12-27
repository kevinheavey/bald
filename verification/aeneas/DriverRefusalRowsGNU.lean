import DriverRefusalRows
import DriverReadJoinSnapshots

/-! Specialize to the ordered reads selected by the GNU interpreter.
The binder and diagnostic need only agree with the resulting program. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverRefusalRows
open DriverReadJoin DriverGnuDomain DriverProductionRoot.Bald
open DriverProductionRefusal bald_undefined_diagnose.DriverDiagLive
open bald_undefined_diagnose.DriverDiagnosticRoom
open bald_undefined_diagnose.bald_input_types (GlobalId)
open DriverProductionCarry (Kept)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable (settings : LinkReference.Command.State → BaldStage.Settings) (i : BaldStage.Inner)

/-- In the concrete reader instance the call actually returns this pair,
independently of whether any binding or diagnostic job exists. -/
theorem reached (wide : System.Platform.numBits = 64) (par : bald_par.Par)
    (origin : Nat → bald_output_apply_types.bald_input_origin.Origin →
      bald_output_apply_types.bald_input_origin.Origin)
    (tail : LinkRoutes.Calls (Types i (Kept Sample.World))) :
    ∃ u v, LinkRoutes.Ideal.objects
        (production (DriverReadJoin.source (sampleReader par origin) (command settings)) tail)
        MissingPair.files (argv true ["a.o","b.o"]) = some [u,v] ∧
      Nonempty (Source (sampleReader par origin) u) ∧
      BaldStage.Reads v LinkShared.second LinkShared.info₂ ∧ u.rows 1 = [pc] ∧
      ∃ x, u.file.symbols.val[2]? = some x ∧ x.st_info = 16#u8 ∧ x.st_shndx = 0#u16 ∧
        BaldStage.text u.file.strtab x.st_name.val = [103] := by
  obtain ⟨us,batch,_,objects,_⟩ := snapshots wide par origin settings i tail .renamed
  obtain ⟨u,v,list,⟨src⟩,provider⟩ := pair (contracts wide par origin) batch
  exact ⟨u,v,objects.trans (congrArg some list),⟨src⟩,provider,exactRows src.read,
    undefinedSymbol src.read src.empty⟩

theorem hit {ρ τ σ : Type} [Foreign ρ] [Calls ρ] [Quiet ρ] [QuietTables ρ] [QuietClasses ρ]
    [bald_output_apply_types.Foreign τ] [bald_undefined_diagnose.Foreign σ]
    [bald_undefined_diagnose.Calls σ] {r : Reader ρ τ} (laws : Contracts r)
    (tail : LinkRoutes.Calls (Types i τ)) {p : BaldStage.Program τ}
    (read : LinkRoutes.Ideal.objects
        (production (DriverReadJoin.source r (command settings)) tail)
        MissingPair.files (argv true ["a.o","b.o"]) = some p.files)
    {a : Access σ} {j : Job σ} (handoff : Handoff r a p j)
    {id : GlobalId} (nums : Numbers j id) (strict : Strict j.args)
    (tables : Consistent j.res j.args) (host : Std.Usize.max = 2^64 - 1)
    (few : j.res.globals.val.length < 2^32) (prefixOK : checkedPrefix j.res = true) :
    ∃ h : Hit j, Exact p id h := by
  obtain ⟨us,batch,_,objects,_⟩ := gnu (strip := true) settings r laws i tail
    (DriverUnifiedScope.raw (DriverUnifiedScope.inhabited .renamed)) (ready .renamed)
  obtain ⟨u,v,list,⟨src⟩,provider⟩ := pair laws batch
  have files : p.files = [u,v] := (Option.some.inj (read.symm.trans objects)).trans list
  exact assemble handoff files src provider nums strict tables host few prefixOK

#print axioms reached
#print axioms hit
end LinkReference.Equivalence.DriverRefusalRows
