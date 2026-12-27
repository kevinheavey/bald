import DriverAfterOptionsMir
import DriverProductionCommandSelector

open Aeneas Aeneas.Std Result bald_args
namespace LinkReference.Equivalence.DriverAfterOptions
open DriverProductionCommand

variable {σ : Type} [Foreign σ] {s : bald_args_state.ParseState (σ := σ)}

/-- The projection of the reply needed from the upstream parse. -/
def watched (u : bald_args_state.ParseState (σ := σ)) :=
  (u.input.native_argv.tokens.val.length,u.input.native_argv.consumed.val,
   u.input.default_dirlist,u.input.groups.grouping,u.input.groups.lld.lib_error,
   u.macho.ld64_syntax,u.optimization.emulation_error,u.optimization.args.emulation,
   u.common.deferred_print,u.common.print_version,u.common.information.no_standard_libraries,
   u.elf_layout.named_address_error,u.elf_layout.short_address_errors.val,
   u.elf_layout.args.control.dot_addresses)

/-- Select the queries of the same GNU parser driver as invoke. The
caller uses bare ld.bfd, with no LDEMULATION or COLLECT_GCC setting. -/
def linked (u : bald_args_state.ParseState (σ := σ)) (unknown : Nat) : Result (Exit σ) := do
  let selected ← bald_args_pe_gnu.ParserDriver.of .Gnu .Other true false
  let pe ← bald_args_pe_gnu.ParserDriver.is_pe selected
  let elfSyntax ← bald_args_pe_gnu.ParserDriver.elf_lld_syntax selected
  let lld ← bald_args_pe_gnu.ParserDriver.lld_semantics selected
  ok (afterOptions u unknown elfSyntax pe lld true "ld.bfd" false false false)

theorem query (n : Nat) :
    linked s n = ok (afterOptions s n false false false true "ld.bfd" false false false) := by
  obtain ⟨sel,_,pe,elfSyntax,lld,_⟩ := selector .Other true false
  simp only [linked,sel,pe,elfSyntax,lld,bind_ok]

/-- This is a test on the actual ParseState. Keep the count as
a scalar so no extensionality assumption on the representation is needed. -/
def Clear (u : bald_args_state.ParseState (σ := σ)) : Prop :=
  ∃ d : Std.U32, d.val = 0 ∧ watched u =
    (0,0,none,.Gnu d,none,false,none,none,none,false,false,none,[none,none,none],false)

theorem reach (h : Clear s) : linked s 0 = ok (.call s false true) := by
  obtain ⟨d,zero,fields⟩ := h
  simp only [watched,Prod.mk.injEq] at fields
  obtain ⟨tokens,consumed,dirs,groups,lib,macho,err,em,print,version,standard,named,short,dot⟩ := fields
  have updated : {s with elf_layout.args.control.dot_addresses := false} = s := by
    rw [← dot]
  have plain : ("ld.bfd".endsWith "-ld.lld" || "ld.bfd".endsWith "-ld.bfd" ||
      "ld.bfd".endsWith "-ld.gold" || "ld.bfd".endsWith "-ld") = false := by decide +kernel
  rw [query,afterOptions]
  simp only [updated]
  simp only [macho,tokens,consumed,err,print,named,short,version,em,
    lib,groups,zero,standard,dirs,Bool.false_or,plain]
  rfl

#print axioms query
#print axioms reach
end LinkReference.Equivalence.DriverAfterOptions
