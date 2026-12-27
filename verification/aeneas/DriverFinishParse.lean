import DriverFinishParseMir

/-! The call and both normal exits of the GNU finishing window. The Rest
dictionary is arbitrary throughout, including its updates to the borrowed
rejection slot. The returned ld64 flag is a separate boundary condition:
Rest has mutable access to MachoArgs during finishing. -/
namespace LinkReference.Equivalence.DriverFinishParse
open Aeneas Aeneas.Std Result bald_args

variable {σ D H J : Type} [Foreign σ]
variable (I : bald_args_finish.Rest (σ := σ) (Steps D H J))
  (lldLink : bald_args_pe.PeArgs (σ := σ) → Bool)
  (trace : Unit → Result Bool)
  (defaults : bald_args_elf.DynamicArgs (σ := σ) → Result (bald_args_elf.DynamicArgs (σ := σ)))
  (diagnostics : D) (s : bald_args_state.ParseState (σ := σ))
  (incremental : H) (rejected : Option (Option J)) (banner : Option String)

abbrev gnu : bald_args_finish.Grammar := ⟨true,true,false⟩

theorem grammar_gnu (pe : lldLink s.pe = false) (ld : s.macho.ld64_syntax = false) :
    grammar lldLink s .Gnu = ok gnu := by
  simp [grammar,bald_args_pe_gnu.ParserDriver.is_pe,bald_args_pe_gnu.ParserDriver.grammar,pe,ld,gnu]

theorem grammar_ld (pe : lldLink s.pe = false) (ld : s.macho.ld64_syntax = false) :
    grammar lldLink s .Ld = ok ⟨false,true,false⟩ := by
  simp [grammar,bald_args_pe_gnu.ParserDriver.is_pe,bald_args_pe_gnu.ParserDriver.grammar,pe,ld]

/-- No success premise. Expose the concrete call, the initial contents of
the mutable Steps borrow, and both continuations on its returned state. -/
theorem invoke (pe : lldLink s.pe = false) (ld : s.macho.ld64_syntax = false) :
    parse_selected I lldLink trace defaults diagnostics s .Gnu incremental rejected banner = (do
      let (result, next) ← bald_args_finish.finish I s gnu ⟨diagnostics,.Gnu,incremental,rejected⟩
      let (packed, last) ← pack .Gnu result next
      respond trace defaults s.common.print_version false banner packed last) := by
  simp [parse_selected,bald_args_pe_gnu.ParserDriver.lld_semantics,parse_tail,finish_parse,
    grammar_gnu lldLink s pe ld]
  congr 1

/-- The five payloads returned by finish move into the corresponding fields.
In particular the PE and ELF records are transported whole. -/
def assembled (out : bald_args_finish.Finished (σ := σ)) : Args σ :=
  ⟨.Gnu,out.relink_ignored_args,out.common,out.elf,out.macho,out.pe⟩

def command (out : bald_args_finish.Finished (σ := σ)) (version : Option String) : Args σ :=
  { assembled out with
    common := {out.common with version_banner := version}
    macho := {out.macho with print_search_dirs := false} }

variable {out : bald_args_finish.Finished (σ := σ)} {rest : Steps D H J}

theorem success (pe : lldLink s.pe = false) (ld : s.macho.ld64_syntax = false)
    (run : bald_args_finish.finish I s gnu ⟨diagnostics,.Gnu,incremental,rejected⟩ = ok (.Ok out,rest)) :
    finish_parse I lldLink diagnostics s .Gnu incremental rejected = ok (.Ok (assembled out),rest) := by
  unfold finish_parse
  rw [grammar_gnu lldLink s pe ld]
  simp [run,pack,assembled]

theorem continued (pe : lldLink s.pe = false) (ld : s.macho.ld64_syntax = false)
    (run : bald_args_finish.finish I s gnu ⟨diagnostics,.Gnu,incremental,rejected⟩ = ok (.Ok out,rest))
    (gnuOut : out.macho.ld64_syntax = false) :
    parse_selected I lldLink trace defaults diagnostics s .Gnu incremental rejected banner =
      ok (.Ok (.Continue (command out banner)),rest,none) := by
  have h := success I lldLink diagnostics s incremental rejected pe ld run
  simp [parse_selected,bald_args_pe_gnu.ParserDriver.lld_semantics,parse_tail,h,respond,post,
    assembled,gnuOut,command]

/-- The ELF catalog instantiates anyhow.Error with Unit. The MIR handlers
also preserve the payload before that instantiation, even for two distinct
errors. Neither operation touches the output slot on this branch. -/
theorem residual {E : Type} (e : E) (driver : Driver) (search lld : Bool)
    (r : Steps D H J) :
    (do
      let (res, next) ← pack (σ := σ) driver (.Err e) r
      respond trace defaults search lld banner res next) = ok (.Err e,r,banner) := by
  simp [pack,respond]

/-- Both question marks preserve the same error and the final Rest state.
In particular a rejection written by finish is visible even on failure.
The mutable banner slot has not yet been taken. -/
theorem failed (pe : lldLink s.pe = false) (ld : s.macho.ld64_syntax = false)
    {e : anyhow.Error}
    (run : bald_args_finish.finish I s gnu ⟨diagnostics,.Gnu,incremental,rejected⟩ = ok (.Err e,rest)) :
    finish_parse I lldLink diagnostics s .Gnu incremental rejected = ok (.Err e,rest) ∧
    parse_selected I lldLink trace defaults diagnostics s .Gnu incremental rejected banner =
      ok (.Err e,rest,banner) := by
  have h : finish_parse I lldLink diagnostics s .Gnu incremental rejected = ok (.Err e,rest) := by
    unfold finish_parse
    rw [grammar_gnu lldLink s pe ld]
    simp [run,pack]
  exact ⟨h,by simp [parse_selected,bald_args_pe_gnu.ParserDriver.lld_semantics,parse_tail,h,respond]⟩

#print axioms grammar_gnu
#print axioms grammar_ld
#print axioms invoke
#print axioms success
#print axioms continued
#print axioms residual
#print axioms failed
end LinkReference.Equivalence.DriverFinishParse
