import KindSections
import CliText

/-! Custom sections use byte-exact exclusions and a byte prefix. Neither
the named metadata exceptions nor compression change this decision. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link runtime
open Wasm.Kind.Link
namespace Wasm.Runtime

def ordinary (s : Str) := !(decide (s = toStr ".llvmbc") || decide (s = toStr ".llvmcmd"))
def dwarf (s : Str) := (CliText.bytes (toStr ".debug_")).isPrefixOf (CliText.bytes s)

theorem strips (s : Strip) (z : Bool) :
    (sections s z).strips_debug = ok (!(keeps s)) := by
  cases s <;> simp [sections,keeps,Sections.strips_debug,
    core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    Sections.Insts.CoreCmpPartialEqSections.eq,
    Discriminant.read_discriminant,Sections.read_discriminant]

theorem custom (o : Options) (s : Strip) (z : Bool) (query : Str)
    (pol : o.sections = sections s z) :
    runtime_custom o query = ok (ordinary query && (keeps s || !dwarf query)) := by
  simp only [runtime_custom,Options.keep_custom,core.str.traits.PartialEqStr.eq,bind_ok,
    pol,strips,CliText.starts,ordinary,dwarf]
  cases decide (query = toStr ".llvmbc") <;> cases decide (query = toStr ".llvmcmd") <;>
    cases keeps s <;> simp

#print axioms strips
#print axioms custom
end Wasm.Runtime
