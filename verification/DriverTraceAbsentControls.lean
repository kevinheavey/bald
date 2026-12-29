import DriverTraceAbsentPair
import DriverRouteMixMeaning

/-! Check the finish boundary independently of the job split. The
stripped PC32 image has no build-ID descriptor, and its cut lies past
the complete program table. -/
namespace LinkReference.Equivalence.DriverTraceAbsent.Controls
open DriverPositiveExample
open DriverReadPages.Pair (table)
open DriverStaticOpenFinish.Example (parsed_is calls meaning written)
open DriverStaticOpenFinish (disabled)
open SystemLink.Meaning hiding table
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 100000000

private theorem transfer {a b : ByteArray} (ext : LinkFinish.Extends a b)
    (word : (Relr.Elf.Format.of a).word = 8)
    (info : ∃ y, LinkFinish.Image.read a = .ok y ∧ y.cut = 8194 ∧ y.identity = none) :
    Kept a b 4 := by
  rcases ext with rfl | ⟨x,read,same⟩
  · exact fun _ _ => rfl
  obtain ⟨y,ok,cut,noId⟩ := info
  obtain rfl := Except.ok.inj (read.symm.trans ok)
  intro i h
  change (32 ≤ i ∧ i < 40) ∨ (56 ≤ i ∧ i < 58) ∨
    (∃ j < 4, 64 + 56*j ≤ i ∧ i < 64 + 56*j + 4) at h
  refine same i ?_ ?_ ?_
  · rw [cut]
    rcases h with h | h | ⟨j,hj,lo,hi⟩ <;> omega
  · simp only [LinkFinish.directoryField,Relr.Elf.Format.tableField,Relr.Elf.Format.header,word]
    rcases h with h | h | ⟨j,hj,lo,hi⟩ <;> omega
  · intro p n id
    rw [noId] at id
    contradiction

theorem kept {b} (ext : LinkFinish.Extends PC.own b) : Kept PC.own b table.length := by
  have word : (Relr.Elf.Format.of PC.own).word = 8 := by
    rw [← PC.file_is]
    decide_cbv
  have info : ∃ y, LinkFinish.Image.read PC.own = .ok y ∧ y.cut = 8194 ∧ y.identity = none := by
    rw [← PC.file_is,parsed_is]
    exact ⟨_,rfl,rfl,rfl⟩
  exact transfer ext word info

theorem extended : DriverTraceOwes.noHeader DriverRouteMix.symtab.result = true :=
  missing Pair.plan Pair.stripped (kept DriverRouteMix.extendsOwn)

theorem replay : Owes (driven (disabled calls)) meaning .traces := by
  apply owes rfl
  · intro disk args p linked
    obtain ⟨⟨rfl,rfl⟩,ask,_⟩ := linked
    rw [DriverAuditExcused.uniqueSelection ask PC.bfd.1]
    exact DriverFramesPair.Example.regularPair
  · intro disk args p extra keep x t l b ready wrote
    obtain rfl := ready.chose.knows.1
    rw [← Option.some.inj ((written t l).symm.trans wrote),PC.file_is]
    exact ⟨_,_,Pair.plan,Pair.stripped,fun _ _ => rfl⟩

/-- Replacing GNU_STACK by an empty SFrame header keeps all three LOADs
and the count. The raw tag check must still fail. -/
theorem replaced :
    DriverTraceOwes.noHeader (PC.lead.set! 232 0x54) = false ∧
    ¬ Kept PC.own (PC.lead.set! 232 0x54) table.length := by
  have bad : DriverTraceOwes.noHeader (PC.lead.set! 232 0x54) = false := by kernel_rfl
  exact ⟨bad,fun h => Bool.false_ne_true (bad.symm.trans (missing Pair.plan Pair.stripped h))⟩

#print axioms kept
#print axioms extended
#print axioms replay
#print axioms replaced
end LinkReference.Equivalence.DriverTraceAbsent.Controls
