import ArgsPeGnu
import LiteralText

/-! The modes of the command-line parser and what each one decides. -/
open Aeneas Aeneas.Std Result bald_args_pe_gnu
open bald_driver_options (Driver)
namespace PeParserMode
variable {σ : Type} [Foreign σ]
set_option linter.unusedSimpArgs false

/-- What the parser asks of its mode: the grammar, whether the link is PE, whether LLD's syntax and its
semantics apply, the option table of a GNU x86 emulation, and whether
the program is ld64.lld. -/
def answers : ParserDriver → Driver × Bool × Bool × Bool × Option Bool × Bool
  | .Native => (.Native,false,false,true,none,false)
  | .Gnu => (.Gnu,false,false,false,none,false)
  | .Ld => (.Ld,false,false,true,none,false)
  | .GnuPe .Unspecified => (.GnuPe,true,false,false,none,false)
  | .GnuPe .I386 => (.GnuPe,true,false,false,some true,false)
  | .GnuPe .Amd64 => (.GnuPe,true,false,false,some false,false)
  | .Elf bfd => (.Elf,false,true,!bfd,none,false)
  | .Macho pe lld => (.Macho,pe,false,false,none,lld)
  | .Coff pe => (.Coff,pe,false,false,none,false)
  | .Mingw => (.Mingw,true,true,true,none,false)

theorem answers_exact (mode : ParserDriver) :
    ParserDriver.grammar mode = ok (answers mode).1 ∧ ParserDriver.is_pe mode = ok (answers mode).2.1 ∧
      ParserDriver.elf_lld_syntax mode = ok (answers mode).2.2.1 ∧
      ParserDriver.lld_semantics mode = ok (answers mode).2.2.2.1 ∧
      ParserDriver.gnu_pe_i386 mode = ok (answers mode).2.2.2.2.1 ∧ ParserDriver.lld_macho mode = ok (answers mode).2.2.2.2.2 := by
  rcases mode with _ | _ | _ | t | b | ⟨b,l⟩ | b | _ <;> (try cases t) <;> (try cases b) <;> (try cases l) <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- No two modes give the same answers. -/
theorem modes_distinct (a b : ParserDriver) : answers a = answers b ↔ a = b := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  rcases a with _ | _ | _ | t | x | ⟨x,_⟩ | x | _ <;> rcases b with _ | _ | _ | u | y | ⟨y,_⟩ | y | _ <;>
    (try cases t) <;> (try cases u) <;> simp_all [answers]

/-- Scripts see later directories from the start with LLD's syntax, at the first explicit script with its
semantics alone, and never otherwise. -/
theorem script_policy (mode : ParserDriver) : ParserDriver.script_search mode = ok (
    if (answers mode).2.2.1 then .BeforeParsing else if (answers mode).2.2.2.1 then .AtExplicitScript else .ParsedDirectories) := by
  rcases mode with _ | _ | _ | t | b | ⟨b,_⟩ | b | _ <;> (try cases t) <;> (try cases b) <;> rfl

/-- The configured emulation's name chooses the GNU option table. -/
theorem configured_table (bfd lld : Bool) :
    (Emulation.named (toStr "i386pe") >>= (ParserDriver.of .GnuPe · bfd lld)) = ok (.GnuPe .I386) ∧
      (Emulation.named (toStr "i386pep") >>= (ParserDriver.of .GnuPe · bfd lld)) = ok (.GnuPe .Amd64) := by
  constructor <;> simp [Emulation.named,LiteralText.toStr_inj,ParserDriver.of,Emulation.is_pe,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    Emulation.Insts.CoreCmpPartialEqEmulation,Emulation.Insts.CoreCmpPartialEqEmulation.eq]

#print axioms answers_exact
#print axioms modes_distinct
#print axioms script_policy
#print axioms configured_table
end PeParserMode
