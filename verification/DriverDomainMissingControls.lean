import DriverDomainMissingDiagnostic
import DriverGnuDomainPositive
import DriverMissingStrongControls

/-! Both outcomes on one raw domain. Neither branch of Extended inspects
the selected program or the result of the link. -/
namespace LinkReference.Equivalence.DriverGnuDomain.Strict
open DriverMissingStrong DriverPositiveExample
open DriverRouteEvidence.Witness (args)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

theorem callerBytes : regularForShared SystemImport.caller = true ∧
    regular SystemImport.caller = false := by
  rw [← SystemImport.mo_is]
  decide_cbv

section
-- Keep the modified file folded during evaluation, just as for SystemImport.mo.
private opaque changedPack : {b : ByteArray // b =
    LinkShared.bytesOf (SystemImport.callerWords.set 35 0x400000001)} := ⟨_,rfl⟩
private def changed := changedPack.val
private theorem changedEq : changed = LinkShared.bytesOf (SystemImport.callerWords.set 35 0x400000001) :=
  changedPack.property

private theorem changedSize : changed.size = 888 := by
  rw [changedEq]
  exact SystemImport.word_size _

private theorem changedByte (p : Nat) : Relr.Elf.bytes changed p =
    (SystemImport.callerWords.set 35 0x400000001).getD (p/8) 0 / 256^(p%8) % 256 := by
  rw [changedEq]
  exact SystemImport.word_bytes _ p

attribute [local cbv_opaque] changed
attribute [local cbv_eval] changedSize changedByte

/-- Change only the second text r_info from REX_GOTPCRELX to the
absolute relocation that is admitted in data. Keep symbol index 4. -/
theorem wrongSection :
    SystemImport.callerWords[35]? = some 0x40000002a ∧
    regularForShared (LinkShared.bytesOf (SystemImport.callerWords.set 35 0x400000001)) = false := by
  rw [← changedEq]
  refine ⟨by decide_cbv, Bool.eq_false_iff.mpr ?_⟩
  intro ok
  simp only [regularForShared, Bool.and_eq_true] at ok
  -- Row 2 is .rela.text. Only this row is needed to refute the universal check.
  have row := List.all_eq_true.mp ok.2 2 (by decide_cbv)
  revert row
  decide_cbv

end

theorem member : Extended Pair.files Pair.args := by
  refine .inr ⟨["m.o","b.o"],rfl,by decide,by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide +kernel,by decide +kernel,rfl,SystemImport.caller,by simp [Pair.files],callerBytes.1⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,LinkShared.second,by simp [Pair.files],includes callee⟩

theorem missing : Missing Pair.files Pair.args Pair.program Pair.code Pair.load :=
  ⟨member,Pair.asks,Pair.rooted,Pair.lacks⟩

theorem witness : Extended Pair.files Pair.args ∧ MeantFor inv Pair.files Pair.args ∧
    ClashesFor inv Pair.files Pair.args ∧ referenceFor inv Pair.files Pair.args = none :=
  ⟨missing.member,missing.meant,missing.clash,reference_clashes_for missing.clash⟩

/-- Even when other live rows are added, the symbol at the missing
load is reported. The other reference in the same section resolves. -/
theorem strictError {live} (kept : Pair.report.uses Pair.program ⊆ live) :
    Pair.program.plan.lacks (Pair.program.link.key Pair.code.file Pair.call.symbol) = false ∧
    ∃ i, Pair.table.lookup Pair.code.file Pair.load.symbol = some i ∧ i ∈ Pair.table.errors live :=
  ⟨Pair.resolved.2.2.2.2,missing.error Pair.fits Pair.tracks kept⟩

theorem controls :
    Pair.table.errors (Pair.report.uses Pair.program) = [0] ∧
    {Pair.table with reportObjects := false}.errors (Pair.report.uses Pair.program) = [] ∧
    Pair.table.errors [(0,Pair.call),(0,Pair.dataRef)] = [] ∧
    {Pair.table with undefined := []}.errors (Pair.report.uses Pair.program) = [] := by
  rw [Pair.uses]
  decide +kernel

/-- Even under -shared, renaming an ET_DYN provider to b.o cannot
put it in this domain of regular inputs. -/
theorem library (fs : CoreLink.Files) (read : fs.read "b.o" = some SystemImport.library) :
    ¬ Extended fs Pair.args := by
  rintro (old | ⟨ps,eq,_,_,direct⟩)
  · exact noShared fs _ old
  · have paths : ps = ["m.o","b.o"] := by simpa [Pair.args,words] using eq.symm
    obtain ⟨_,_,_,b,disk,small⟩ := direct "b.o" (by simp [paths])
    rw [read] at disk
    have bad : regularForShared SystemImport.library = false := by
      rw [← SystemImport.so_is]
      apply Bool.eq_false_iff.mpr
      intro ok
      simp only [regularForShared, header, Bool.and_eq_true, beq_iff_eq, and_assoc] at ok
      -- A shared library has e_type = ET_DYN, but the header requires ET_REL.
      obtain ⟨_,_,_,_,_,_,_,_,rel,_⟩ := ok
      revert rel
      decide_cbv
    rw [← Option.some.inj disk] at small
    exact Bool.noConfusion (bad.symm.trans small)

/-- Removing -z defs leaves the files intact but loses raw membership. -/
theorem loose (fs : CoreLink.Files) (ps : List String) :
    ¬ Extended fs (["-shared","-z","noexecstack","-o","out"] ++ ps) := by
  rintro (old | ⟨_,eq,_⟩)
  · exact noShared fs _ old
  · simp [words] at eq

/-- The same implementation must return a conforming file for PC32 and
refuse the strict command. Use acceptance only for the positive case. -/
theorem outcomes {bald} (eqv : SystemEquivalentIfFor inv Extended bald) :
    (∃ out, bald PC.files args = some out ∧ Shows PC.program out) ∧
    bald Pair.files Pair.args = none := by
  have old : SystemEquivalentIfFor inv Domain bald := {
    accepts f xs p h := eqv.accepts f xs p (.inl h)
    refuses f xs h := eqv.refuses f xs (.inl h)
    agrees f xs p a b h := eqv.agrees f xs p a b (.inl h)
  }
  exact ⟨mustLink old,eqv.refuses _ _ member missing.clash⟩

#print axioms wrongSection
#print axioms witness
#print axioms strictError
#print axioms controls
#print axioms library
#print axioms loose
#print axioms outcomes
end LinkReference.Equivalence.DriverGnuDomain.Strict
