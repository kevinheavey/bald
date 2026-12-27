import DriverFinishInvokeRun
import DriverFinishInvokeFrame
import DriverPreFinishReady
import DriverProductionCommandSelector

/-! Join the bb195 → bb277 certificate to the GNU finishing caller. The
upstream GNU grammar specializes _46 in DriverPreFinish. The selected
driver is the same _34 queried for that grammar, for LLD semantics and
for the mutable Steps borrow. No separately chosen output Args. -/
namespace LinkReference.Equivalence.DriverFinishInvoke
open Aeneas Aeneas.Std Result bald_args
open CommandOptions CommandHanded DriverFinishParse DriverProductionCommand
open DriverPreFinish (Observe Direct Reaches Columns Env State)
set_option maxHeartbeats 1200000

variable {σ D H J : Type} [Foreign σ] {obs : Observe σ} {s t : State σ}
  {b : Bald σ} {strip : Bool} {paths : List String} {env : Env}
  {selected : Driver} {I : bald_args_finish.Rest (σ := σ) (Steps D H J)}

theorem selected_iff :
    bald_args_pe_gnu.ParserDriver.grammar selected = ok .Gnu ↔ selected = .Gnu := by
  cases selected <;> simp [bald_args_pe_gnu.ParserDriver.grammar]

/-- The exact query used by DriverAfterOptions.linked. -/
theorem selection :
    bald_args_pe_gnu.ParserDriver.of .Gnu .Other true false = ok .Gnu ∧
    bald_args_pe_gnu.ParserDriver.grammar .Gnu = ok .Gnu :=
  ⟨(DriverProductionCommand.selector .Other true false).1,selected_iff.mpr rfl⟩

variable (trace : Unit → Result Bool)
  (binding : bald_args_elf.DynamicArgs (σ := σ) → Result (bald_args_elf.DynamicArgs (σ := σ)))
  (diagnostics : D) (hints : H) (slot : Option J)

/-- Consume a producer's actual post-state, for either outcome. The
version slot is the one passed to take, which need not be the external
link banner. Only the contents of the borrow are visible to Rest. -/
theorem at277 (d : Direct obs s) (reached : Reaches obs s env t)
    (driver : bald_args_pe_gnu.ParserDriver.grammar selected = ok .Gnu)
    (I : bald_args_finish.Rest (σ := σ) (Steps D H J)) (banner : Option String) :
    t = s ∧ selected = .Gnu ∧ t.common.print_version = false ∧
    bald_args_pe_gnu.ParserDriver.lld_semantics selected = ok false ∧
    grammar obs.lldLink t selected = ok ⟨true,true,false⟩ ∧
    parse_selected I obs.lldLink trace binding diagnostics t selected hints (some slot) banner = (do
      let (result,next) ← bald_args_finish.finish I s gnu ⟨diagnostics,selected,hints,some slot⟩
      let (packed,last) ← pack selected result next
      respond trace binding false false banner packed last) := by
  have same := (d.exact.mp reached).2
  subst t
  obtain rfl := selected_iff.mp driver
  have pe : obs.lldLink s.pe = false := congrArg Columns.peLink d.fields
  have ld : s.macho.ld64_syntax = false := congrArg Columns.ld64 d.fields
  have quiet : s.common.print_version = false := congrArg Columns.version d.fields
  refine ⟨rfl,rfl,quiet,rfl,grammar_gnu _ _ pe ld,?_⟩
  rw [invoke _ _ _ _ _ _ _ _ _ pe ld,quiet]

/-- Both question marks propagate the error, including the replacement
rejection slot and the exact final diagnostics and hints returned by Rest. -/
theorem failure (d : Direct obs s) (reached : Reaches obs s env t)
    (driver : bald_args_pe_gnu.ParserDriver.grammar selected = ok .Gnu)
    (banner : Option String) {e : anyhow.Error} {last : Steps D H J}
    (err : bald_args_finish.finish I t gnu ⟨diagnostics,selected,hints,some slot⟩ =
      ok (.Err e,last)) :
    parse_selected I obs.lldLink trace binding diagnostics t selected hints (some slot) banner =
      ok (.Err e,last,banner) := by
  rw [(at277 trace binding diagnostics hints slot d reached driver I banner).2.2.2.2.2]
  rw [(d.exact.mp reached).2] at err
  simp [err,pack,respond]

theorem checkFailed (d : Direct obs s) (ready : CommandEnd.Ready s b)
    (reached : Reaches obs s env t) (banner : Option String)
    {e : anyhow.Error} {last : Steps D H J}
    (err : I.check ⟨diagnostics,.Gnu,hints,some slot⟩ t = ok (.Err e,last)) :
    parse_selected I obs.lldLink trace binding diagnostics t .Gnu hints (some slot) banner =
      ok (.Err e,last,banner) := by
  apply failure trace binding diagnostics hints slot d reached selection.2 banner
  have same := (d.exact.mp reached).2
  subst t
  have start := checked ready.simple d.mode err
  simp [bald_args_finish.finish,start,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Facts about the very argument supplied to Continue. The external
link banner is outside the call on the discarded-banner path. The local
other_banner enters empty, so even an old Finished banner is overwritten. -/
structure Returned (s : State σ) (b : Bald σ) (out : bald_args_finish.Finished (σ := σ))
    (a : Args σ) : Prop where
  exactArgs : a = command out none
  driver : a.driver = .Gnu
  ignored : a.relink_ignored_args = s.relink_ignored_args
  common : a.common = {out.common with version_banner := none}
  banner : a.common.version_banner = none
  elf : a.elf = out.elf
  pe : a.pe = out.pe
  macho : a.macho = {s.macho with print_search_dirs := false}
  gnuOut : out.macho.ld64_syntax = false
  multiple : a.common.allow_multiple_def = false
  warnings : a.common.no_warnings = false
  gc : a.elf.layout.gc_sections = false
  order : a.elf.layout.section_ordering_script = none
  policy : ∃ now, told ⟨a.common,a.elf⟩ b.dynamic.args.dynamic_data = ok now ∧ Policy now

theorem continued (d : Direct obs s) (reached : Reaches obs s env t)
    (c : Carries (DriverProductionCommand.scanned strip paths) b)
    (ready : CommandEnd.Ready t b) (ordinary : t.common.icf ≠ .SafeThunks)
    {out : bald_args_finish.Finished (σ := σ)} {last : Steps D H J}
    (finished : bald_args_finish.finish I t gnu ⟨diagnostics,.Gnu,hints,some slot⟩ =
      ok (.Ok out,last)) :
    parse_selected I obs.lldLink trace binding diagnostics t .Gnu hints (some slot) none =
      ok (.Ok (.Continue (command out none)),last,none) ∧
    Returned t b out (command out none) := by
  have same := (d.exact.mp reached).2
  subst t
  have pe : obs.lldLink s.pe = false := congrArg Columns.peLink d.fields
  have ld : s.macho.ld64_syntax = false := congrArg Columns.ld64 d.fields
  obtain ⟨macho,ignored⟩ := frame ready ordinary rfl rfl finished
  have gnuOut := (congrArg bald_args_macho.MachoArgs.ld64_syntax macho).trans ld
  obtain ⟨multiple,warnings,gc,order,policy⟩ :=
    DriverProductionCommand.finish c ready rfl rfl finished
  exact ⟨DriverFinishParse.continued _ _ _ _ _ _ _ _ _ pe ld finished gnuOut,
    ⟨rfl,rfl,ignored,rfl,rfl,rfl,rfl,by simp [command,macho],gnuOut,
      multiple,warnings,gc,order,policy⟩⟩

/-- Start with the producer's Direct and Ready, or specialize to parts s
when it supplies the full word-reader state. Only callback effects,
non-invalid style and the untracked ICF exclusion remain at finish. -/
theorem preFinish (d : Direct obs s) (ready : CommandEnd.Ready s b)
    (envOK : env = none ∨ env = some [48] ∨ env = some [49])
    (c : Carries (DriverProductionCommand.scanned strip paths) b)
    (ordinary : s.common.icf ≠ .SafeThunks)
    (valid : ∀ e, s.elf_layout.build_id ≠ .Invalid e)
    {o : bald_args_finish.Outputs} {inputs : bald_args_state.InputState}
    (calls : Calls I s ⟨diagnostics,.Gnu,hints,some slot⟩ o inputs) :
    ∃ t out last, Reaches obs s env t ∧ t = s ∧ CommandEnd.Ready t b ∧
      t.common.print_version = false ∧ grammar obs.lldLink t .Gnu = ok ⟨true,true,false⟩ ∧
      bald_args_finish.finish I t gnu ⟨diagnostics,.Gnu,hints,some slot⟩ = ok (.Ok out,last) ∧
      parse_selected I obs.lldLink trace binding diagnostics t .Gnu hints (some slot) none =
        ok (.Ok (.Continue (command out none)),last,none) ∧
      Returned t b out (command out none) ∧
      (command out none).common.output = o.image ∧ (command out none).common.inputs = inputs.inputs ∧
      (command out none).elf.output_kind = .Executable := by
  obtain ⟨t,reached,same,h,_,_,_,quiet,_⟩ := DriverPreFinish.preFinish d ready envOK
  subst t
  obtain ⟨out,last,finished,image,files,kind⟩ := run c h d.mode d.explicit ordinary valid calls
  obtain ⟨result,fields⟩ := continued trace binding diagnostics hints slot d reached c h ordinary finished
  exact ⟨_,out,last,reached,rfl,h,quiet,grammar_gnu _ _ (congrArg Columns.peLink d.fields)
    (congrArg Columns.ld64 d.fields),finished,result,fields,image,files,kind⟩

#print axioms selected_iff
#print axioms selection
#print axioms at277
#print axioms failure
#print axioms checkFailed
#print axioms continued
#print axioms preFinish
end LinkReference.Equivalence.DriverFinishInvoke
