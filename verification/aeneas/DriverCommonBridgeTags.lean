import DriverPcCombinePairInput

/-! Read the same symbol tables in the ELF64 reference reader and
the PC bin exclusion. Keep row zero and the unresolved f in a.o. -/
namespace LinkReference.Equivalence.DriverCommonBridge
open DriverPositiveExample Relr.Elf.Objects DriverPcCombine
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def pair := [PC.first, LinkShared.second]

def tags (f : FileInfo) := f.symbols.toList.map fun z => (z.binding,z.sect)

def decoded (b : ByteArray) := (readInfoAs 8 1 b).toOption.map tags

theorem numeric :
    pair.map decoded = [some [(0,0),(1,1),(1,0)],some [(0,0),(1,1)]] ∧
    pair.map anyCommon = [false,false] ∧ pcCommon = false := by
  refine ⟨?_,?_,pc_inputs.2⟩
  · kernel_rfl
  · decide +kernel

/-- Flip the section index on the *provider*, without touching the
undefined reference. The PC bin test must now see SHN_COMMON. -/
def tentative := (LinkShared.second.set! (0x1c0+24+6) 0xf2).set! (0x1c0+24+7) 0xff

theorem changed :
    decoded tentative = some [(0,0),(1,LinkIndex.inputCommon)] ∧
    (anyCommon PC.first || anyCommon tentative) = true ∧
    DriverGnuDomain.regular tentative ≠ true := by
  have yes : anyCommon tentative = true := by decide +kernel
  exact ⟨by kernel_rfl,by rw [yes]; simp,fun h =>
    Bool.false_ne_true ((no_candidates h).2.symm.trans yes)⟩

#print axioms numeric
#print axioms changed
end LinkReference.Equivalence.DriverCommonBridge
