import DriverFinishParse
import DriverProductionCommandFinish

/-! The policy read on the actual Continue argument. The banner write
does not affect any input to CommandHanded.told. -/
namespace LinkReference.Equivalence.DriverFinishParse
open Aeneas Aeneas.Std Result bald_args
open CommandOptions CommandHanded DriverProductionCommand

variable {σ D H J : Type} [Foreign σ]

theorem policy_continue {strip : Bool} {paths : List String} {b : Bald σ}
    (c : Carries (scanned strip paths) b)
    {s : bald_args_state.ParseState (σ := σ)} (ready : CommandEnd.Ready s b)
    {I : bald_args_finish.Rest (σ := σ) (Steps D H J)}
    {lldLink : bald_args_pe.PeArgs (σ := σ) → Bool}
    (pe : lldLink s.pe = false) (ld : s.macho.ld64_syntax = false)
    {diagnostics : D} {incremental : H} {rejected : Option (Option J)}
    {out : bald_args_finish.Finished (σ := σ)} {rest : Steps D H J}
    (run : bald_args_finish.finish I s gnu ⟨diagnostics,.Gnu,incremental,rejected⟩ = ok (.Ok out,rest))
    (gnuOut : out.macho.ld64_syntax = false)
    (trace : Unit → Result Bool)
    (defaults : bald_args_elf.DynamicArgs (σ := σ) → Result (bald_args_elf.DynamicArgs (σ := σ)))
    (banner : Option String) :
    ∃ a : Args σ,
      parse_selected I lldLink trace defaults diagnostics s .Gnu incremental rejected banner =
        ok (.Ok (.Continue a),rest,none) ∧
      a.driver = .Gnu ∧ a.common.version_banner = banner ∧ a.elf = out.elf ∧
      a.common.allow_multiple_def = false ∧ a.common.no_warnings = false ∧
      a.elf.layout.gc_sections = false ∧ a.elf.layout.section_ordering_script = none ∧
      ∃ now, told ⟨a.common,a.elf⟩ b.dynamic.args.dynamic_data = ok now ∧ Policy now := by
  obtain ⟨multiple,warnings,gc,order,now,read,policy⟩ :=
    DriverProductionCommand.finish c ready (g := gnu) rfl rfl run
  exact ⟨command out banner,continued I lldLink trace defaults diagnostics s incremental rejected
    banner pe ld run gnuOut,rfl,rfl,rfl,multiple,warnings,gc,order,now,read,policy⟩

#print axioms policy_continue
end LinkReference.Equivalence.DriverFinishParse
