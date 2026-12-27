import DriverCommandInit

namespace DriverCommandInit.Controls
open Aeneas Aeneas.Std
open LinkReference.Equivalence.DriverGnuDomain (argv)

/-- A real translated Parse. The inactive fixture represents ordinary
words. The active fixture tests loss of tokens at the handoff only. -/
private def plain : bald_native_argv.Parse :=
  ⟨false, alloc.vec.Vec.from [] (by simp), 0#usize⟩

private def marked : bald_native_argv.Parse :=
  ⟨true, alloc.vec.Vec.from [(9#usize, 2#usize)] (by simp; scalar_tac), 1#usize⟩

theorem witness (strip : Bool) :
    let line := argv strip ["a.o", "b.o"]
    ∃ r, parse_with_diagnostics_inner (gnu 7 plain (some 12) none .inputs line) = some r ∧
      r.call.input = (line, .options, some "ld.bfd") ∧ r.call.errors = (7, []) ∧
      r.call.rejected = some 12 ∧ r.call.native.active = false :=
  ⟨_, operands 7 plain (some 12) none .inputs strip, rfl, rfl, rfl, rfl⟩

theorem forwarding :
    let line := argv false ["a.o", "b.o"]
    ∃ r, parse_with_diagnostics_inner (gnu () marked (none : Option Unit) (some false) .macho line) = some r ∧
      r.call.native.tokens.val = [(9#usize, 2#usize)] ∧ r.call.native.consumed = 1#usize ∧
      r.call.incremental = some false ∧ r.call.input.2.1 = .macho :=
  ⟨_, operands () marked (none : Option Unit) (some false) .macho false, by simp [marked], rfl, rfl, rfl⟩

private def run (xs : List String) := gnu () plain (some ()) none .options xs

/-- None records leaving this particular MIR path. In particular, an
active root still needs the full operand-aware scan. -/
theorem reject :
    parse_with_diagnostics_inner (run ["--chroot", "/root"]) = none ∧
    parse_with_diagnostics_inner { run (pair true) with defaultPe := true } = none ∧
    parse_with_diagnostics_inner { run (pair false) with selected := .Ld } = none ∧
    warningControls (pair true) .Gnu true = none := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · simp only [parse_with_diagnostics_inner, run, gnu, Chroot.active.1]
    rfl
  · simp only [parse_with_diagnostics_inner, run, gnu, Chroot.pair_clear]
    rfl

#print axioms witness
#print axioms forwarding
#print axioms reject
end DriverCommandInit.Controls
