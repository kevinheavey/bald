import DriverParseFrontCaller
import DriverParseFrontAmbiguous
import DriverParseFrontRead

/-! parse_options through the binding of read. Each catalog has its own
Rust types. Join them at the actual Before projections, shared Slice Str
and call operands, without identifying their foreign models. The entry
point is Driver::Gnu at ParserDriver::of, after the driver scan. -/
namespace DriverParseFront
open Aeneas Aeneas.Std Result bald_args_parser bald_args_pe_gnu
open LinkReference.Equivalence DriverGnuDomain
open DriverParseFrontRead (line before domain literal pc)
open DriverParseFrontCaller (front driver slices start)

/-- The branch conditions are the two derived comparisons in the caller.
The read uses the same slice that entered _13. -/
theorem parseFront {σ : Type} [Foreign σ] [Calls σ] (strip : Bool)
    (em : Emulation) (bfd aliasBit : Bool) :
    Domain DriverPositiveExample.PC.files (DriverGnuDomain.argv strip ["a.o","b.o"]) ∧
    inv.select (DriverGnuDomain.argv strip ["a.o","b.o"]) =
      .ok (⟨.bfd,false⟩,DriverGnuDomain.argv strip ["a.o","b.o"]) ∧
    ParserDriver.of .Gnu em bfd aliasBit = ok .Gnu ∧
    ParserDriver.grammar .Gnu = ok .Gnu ∧
    flags .Gnu = ok (false,before.lld,before.gnu) ∧
    before.lib_dirs.val = [] ∧ before.chroot = none ∧ before.file_remap = none ∧
    front false before.gnu =
      some (26,driver ++ DriverParseFrontCaller.before ++ slices ++ start) ∧
    bald_args_script_files.symbols.before_symbols (σ := σ) none (line strip) = ok (line strip) ∧
    BeforeAmbiguous (line strip) (line strip) ∧
    ∃ s n t, BaldStageCommand.First s before ∧
      bald_args.bald_args_plain.words.start s before (line strip) = ok (n,t) ∧
      n.val = (line strip).val.length ∧ n.val = (if strip then 8 else 7) := by
  have h : (line strip).val = argv strip := literal strip
  have derived : flags .Gnu = ok (false,before.lld,before.gnu) := gnuFlags
  have gnu : before.gnu = true := by
    have eq := derived.symm.trans gnuFlags
    simp only [ok.injEq,Prod.mk.injEq] at eq
    exact eq.2.2
  obtain ⟨s,_,fresh,n,t,ran,count,_⟩ := pc strip
  have selected := grammar em bfd aliasBit
  refine ⟨domain strip,profile (domain strip),selected.1,selected.2.1,derived,
    fresh.quiet.dirs,fresh.quiet.root,rfl,
    (DriverParseFrontCaller.gnu_path_iff ..).2 ⟨rfl,gnu⟩,
    symbols _ _ ?_,ambiguous strip _ h,s,n,t,fresh,ran,count,?_⟩
  · rw [h]
    exact fun x m => (ordinary strip x m).1
  · rw [count,h]
    cases strip <;> rfl

/-- Even making every filesystem operation fail cannot stop this scan. -/
local instance : Foreign Unit := {}
local instance : Calls Unit where
  function0 := fun _ => fail .panic
  function1 := fun _ => fail .panic
  function2 := fun _ _ => fail .panic

theorem noLookup (strip : Bool) :
    bald_args_script_files.symbols.before_symbols (σ := Unit) none (line strip) = ok (line strip) := by
  apply symbols
  rw [show (line strip).val = argv strip from literal strip]
  exact fun x m => (ordinary strip x m).1

#print axioms parseFront
#print axioms noLookup
end DriverParseFront
