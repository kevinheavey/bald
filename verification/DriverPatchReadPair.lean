import DriverPatchRead
import DriverCopyPairExamples
import DriverLivePair
import DriverLatePairReplay
import DriverSignedDispControls

/-! The live input record, the writer and the reader of one GNU ET_EXEC.
Reconstruct the pre-patch file by putting the input field back. This is
a replay witness, without an assumption about intermediate driver state. -/
namespace LinkReference.Equivalence.DriverPatchRead
open SystemLink SystemLink.Meaning LinkRoutes
open DriverPositiveExample.PC
open DriverPCNumber.Examples (code target pc32)
open DriverRouteEvidence.Witness (args)
open DriverDomainRela (decode)
open DriverLivePcWitness (scanInput)
open DriverCopyPair.Examples (AllBytes returned)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 100000000

private theorem encoded :
    own.extract 4099 (4099+4) = Machine.x86.store 4 (CoreLink.Patch.word 4 1) := by
  obtain ⟨_,_,_,value,_,_,bytes⟩ := DriverSignedDisp.Controls.live
  rw [refers,Option.map_some,Option.some.injEq,value,image_machine] at bytes
  change own.extract 4099 4103 = DriverCopyGaps.payload own 4099 1 at bytes
  rw [show 4099+4 = 4103 by decide,bytes,DriverCopyGaps.payload]
  exact congrArg (Machine.x86.store 4) (DriverSignedDisp.insert own 4099 1)

private theorem room : 4099+4 ≤ own.size := by
  rw [← file_is,file_size]
  decide +kernel

def patch (b : ByteArray) (v : Int) : Stores :=
  DriverWriters.emit 4099 (DriverCopyGaps.payload b 4099 v).data.toList

/-- All eight bytes initially match a.o. The four stores change a zero
displacement to one and leave every other file byte untouched. -/
theorem publication :
    ∃ b : ByteArray, b.size = own.size ∧ DriverCopyPair.Retained b first 4096 64 8 [] ∧
      write own (DriverWriters.emit 4099 (first.extract 67 71).data.toList) = b ∧
      signed b 4099 = 0 ∧ write b (patch b 1) = own ∧
      (∀ j, j < 4099 ∨ 4103 ≤ j → own.data[j]? = b.data[j]?) ∧
      signed own 4099 = 1 := by
  let old := first.extract 67 71
  have len : old.size = 4 := by unfold old; kernel_rfl
  let b := old.copySlice 0 own 4099 old.size
  have reset : CoreLink.Patch.put own 4099 old = .ok b :=
    ite_eq_left (by rw [len]; exact room)
  obtain ⟨size,_,read,away⟩ := CoreLink.Patch.put_exact reset
  rw [len] at read away
  have done := restore reset len encoded
  have result := publish b 4099 1 [] (by rw [size]; exact room) (by decide) (by simp)
  rw [List.append_nil,done] at result
  refine ⟨b,size,unpatched (off := 3) returned.2.2.2.1 reset len rfl,
    DriverWriters.put reset,?_,done,
    fun j h => (away j h).symm,result⟩
  have zero := slice len read (off := 0) (by decide)
  exact zero.trans (by unfold old; decide +kernel)

/-- Any use found in the scan is the same physical RELA row. S + A - P
is evaluated with virtual addresses and read at the mapped file offset. -/
theorem live {i n : Nat} {x : SystemLink.Atom} {r : Reloc} (use : DriverLivePair.Use i x n r) :
    r = decode first 168 ∧
    scanInput.plan.place (scanInput.link.key x.file r.symbol) = .inside 1 target.index 0 ∧
    case.home (1,target.index) 0 = some 0x401008 ∧
    case.near (0x401000+r.offset) 4 = some (4096+r.offset) ∧
    (image.fieldOf i r DriverSignedDisp.pc).value = signed own (4096+r.offset) ∧
    signed own (4096+r.offset) = (0x401008 : Int) + r.addend - (0x401000+r.offset : Nat) ∧
    signed own (4096+r.offset) = 1 ∧ AllBytes own := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := DriverLivePair.use_iff.mp use
  obtain ⟨_,_,row,_,place,_⟩ := DriverLivePair.positive
  have eq := (DriverLivePair.use_iff.mp row).2.2.2
  rw [eq] at place
  obtain ⟨_,_,_,value,_⟩ := DriverSignedDisp.Controls.live
  obtain ⟨_,_,_,_,_,_,_,read⟩ := publication
  refine ⟨eq.symm,place,?_,?_,value.trans read.symm,read.trans ?_,read,returned.2.2.2⟩
  · rw [show target.index = 1 by kernel_rfl]
    decide_cbv
  · change case.near 0x401003 4 = some 4099
    decide_cbv
  · decide +kernel

theorem positive :
    DriverGnuDomain.Domain files args ∧
    DriverLivePair.Use 0 ⟨0,code⟩ 0 (decode first 168) ∧
    image.write = .ok own ∧ referenceFor (.driver "ld.bfd") files args = some own ∧
    LinkRoutes.Stage.link (DriverStaticOpenFinish.disabled DriverStaticOpenFinish.Example.calls)
      files args = some own ∧ Shows program own ∧
    File.open own places.startup = .ok opened ∧ opened.view.writes own = [] ∧
    signed own (4096+(decode first 168).offset) = 1 ∧ AllBytes own := by
  obtain ⟨domain,_,use,_⟩ := DriverLivePair.positive
  obtain ⟨ref,openedAt,quiet,_⟩ := returned
  obtain ⟨_,_,_,linked,shows,_⟩ := DriverLatePair.replay
  exact ⟨domain,use,writes,ref,linked,shows,openedAt,quiet,(live use).2.2.2.2.2.2⟩

/-- The last field byte is zero. Changing only it to 0xff is invisible
to the gap check but turns the displacement into a negative number. -/
theorem highByte :
    DriverCopyPair.Retained (store own (4102,255)) first 4096 64 8 [(3,4)] ∧
    signed (store own (4102,255)) 4099 = -16777215 := by
  refine ⟨(DriverCopyPair.Examples.controls 6 (by decide)).mpr (by decide),?_⟩
  have fits := room
  have bytes := encoded
  generalize own = b at fits bytes ⊢
  let bad : ByteArray := ⟨#[1,0,0,255]⟩
  suffices h : signed (store b (4102,255)) 4099 = signed bad 0 by
    exact h.trans (by unfold bad; decide +kernel)
  apply agree
  intro i lt
  by_cases last : i = 3
  · subst i
    have bound : 4102 < b.data.size := show 4102 < b.size from fits
    exact Array.getElem?_setIfInBounds_self_of_lt (a := 255) bound
  have ne : 4102 ≠ 4099+i := by omega
  have eq : b.extract 4099 (4099+4) = ⟨#[1,0,0,0]⟩ := bytes.trans (by kernel_rfl)
  have small : i < 3 := by omega
  have low : ∀ j : Fin 3, (#[1,0,0,0] : Array UInt8)[j.val]? = bad.data[0+j.val]? :=
    by unfold bad; decide +kernel
  exact (Array.getElem?_setIfInBounds_ne (xs := b.data) (a := 255) ne).trans
    ((DriverCopyPair.slice (by rfl) eq lt).trans (low ⟨i,small⟩))

#print axioms highByte
#print axioms publication
#print axioms live
#print axioms positive
end LinkReference.Equivalence.DriverPatchRead
