import DriverCommandInitMir
import DriverGnuDomain

/-! The already selected GNU cut. This stops at argument transfer, before
parse_options constructs ParseState and Before. The caller supplying Parse
can instantiate this with the state *returned* by native argv preparation.
No equality of parsed results, filesystem, or default ParseState is needed. -/
namespace DriverCommandInit
open bald_args_pe_gnu
open LinkReference.Equivalence.DriverGnuDomain (argv)

variable {D R : Type}

def gnu (diag : D) (native : bald_native_argv.Parse) (rejected : Option R)
    (requested : Option Bool) (target : Target) (words : List String) : Frame D R :=
  ⟨diag, some "ld.bfd", requested, target, rejected, false, words, native, .Gnu, none⟩

theorem spelling (strip : Bool) : argv strip ["a.o", "b.o"] = pair strip := by
  cases strip <;> rfl

variable (diag : D) (native : bald_native_argv.Parse) (rejected : Option R)
  (requested : Option Bool) (target : Target) (strip : Bool)

/-- Both -z and -o with their operands stay in the forwarded slice. The
warnings-as-errors and silence edges are both bypassed, so the original
diagnostics and an empty unknown list go to the parser. -/
theorem operands :
    let words := argv strip ["a.o", "b.o"]
    parse_with_diagnostics_inner (gnu diag native rejected requested target words) =
      some ⟨false, false, .Gnu, false, false, none, false,
        ⟨(diag, []), (none, Slash.defaults, .Gnu), native, none, requested,
          rejected, (words, forDriver target .Gnu, some "ld.bfd")⟩⟩ := by
  dsimp only
  rw [spelling]
  have scan := emulation_pair strip
  unfold emulation at scan
  simp only [gnu, parse_with_diagnostics_inner, Chroot.pair_clear, scan, Slash.bfd]
  rfl

/-- The shared fields of BaldStageCommand.Quiet at the input side of
parse_options. ParsedDirectories takes the empty lib_dirs arm. Supplying
the actual prepared state is important even when its active bit is clear. -/
theorem start_inputs (inactive : native.active = false) :
    let words := argv strip ["a.o", "b.o"]
    ∃ r, parse_with_diagnostics_inner (gnu diag native rejected none .inputs words) = some r ∧
      r.call.input = (words, .options, some "ld.bfd") ∧
      r.call.incremental = none ∧ r.call.options.1 = none ∧ r.call.scriptRemap = none ∧
      r.call.native = native ∧ r.call.native.active = false ∧
      ParserDriver.script_search r.call.options.2.2 = Aeneas.Std.Result.ok .ParsedDirectories ∧
      ParserDriver.grammar r.call.options.2.2 = Aeneas.Std.Result.ok .Gnu ∧
      ParserDriver.lld_semantics r.call.options.2.2 = Aeneas.Std.Result.ok false := by
  exact ⟨_, operands diag native rejected none .inputs strip, rfl, rfl, rfl, rfl, rfl, inactive,
    rfl, rfl, rfl⟩

#print axioms spelling
#print axioms operands
#print axioms start_inputs
end DriverCommandInit
