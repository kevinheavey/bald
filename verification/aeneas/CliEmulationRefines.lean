import CliScanRefines
import CliParserRefines

/-! Early response and control scans only need a PE bit. The parser
also distinguishes the two GNU x86 tables. They use the same normalized
name selected from the invocation. -/
open Aeneas Aeneas.Std Result bald_driver_options
open bald_args_pe_gnu (Emulation)
namespace CliDriver.Extracted

def classify (w : Str) : Target :=
  if decide (w = toStr "i386pe") then .pe32
  else if decide (w = toStr "i386pep") then .pe64
  else if decide (w = toStr "arm64pe") || decide (w = toStr "arm64ecpe") ||
      decide (w = toStr "thumb2pe") then .pe
  else .other

def personality : Target → Emulation
  | .other => .Other
  | .pe => .Pe
  | .pe32 => .I386Pe
  | .pe64 => .I386Pep

theorem pe_bit (t : Target) : (personality t).is_pe = ok t.isPe := by
  cases t <;>
    simp [personality, Emulation.is_pe, Target.isPe, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      Emulation.Insts.CoreCmpPartialEqEmulation.eq, Discriminant.read_discriminant, Emulation.read_discriminant]

theorem emulation (w : Str) :
    scan.pe_emulation w = ok (classify w).isPe ∧
    Emulation.named w = ok (personality (classify w)) := by
  simp only [scan.pe_emulation, Emulation.named, bald_args_pe_gnu.bald_driver_options.scan.pe_emulation,
    core.str.traits.PartialEqStr.eq, bind_ok, classify]
  generalize decide (w = toStr "i386pe") = a
  generalize decide (w = toStr "i386pep") = b
  generalize decide (w = toStr "arm64pe") = c
  generalize decide (w = toStr "arm64ecpe") = d
  generalize decide (w = toStr "thumb2pe") = e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [personality, Target.isPe]

/-- Second extraction of the executable identity, through the parser crate. -/
def program : Origin → bald_args_pe_gnu.bald_driver_options.ProgramDriver
  | .native => .Native
  | .bfd => .Gnu
  | .ld => .Ld
  | .elf => .Elf
  | .macho => .Macho
  | .coff => .Coff

/-- For the same successful selector result, the early pass accepts PE
exactly when the parser does. No selector preserves the whole default. -/
theorem agree {α β : Type} [scan.Emulation α] [bald_args_pe_gnu.Resolve β]
    (o : Origin) (args : Slice Str) (fallback : Target) (winner : Option Str)
    (early : scan.selected_emulation (origin o) args fallback.isPe = ok winner)
    (parser : bald_args_pe_gnu.bald_driver_options.scan.selected_emulation (program o) args fallback.isPe =
      ok winner) :
    let t := (winner.map classify).getD fallback
    scan.select_pe (origin o) args fallback.isPe = ok t.isPe ∧
    (personality fallback).overridden (program o) args = ok (personality t) ∧
    (personality t).is_pe = ok t.isPe := by
  cases winner with
  | none =>
    simp only [scan.select_pe, Emulation.overridden, early, parser, pe_bit, bind_ok]
    exact ⟨rfl, rfl, trivial⟩
  | some w =>
    obtain ⟨pe, named⟩ := emulation w
    simp only [scan.select_pe, Emulation.overridden, early, parser, pe_bit, bind_ok]
    exact ⟨pe, named, trivial⟩

end CliDriver.Extracted
