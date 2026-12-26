import DriverPairFinish
import DriverEntryPairOutput
import DriverBuildIdPairExample

/-! The static GNU PC32 replay. The write is shared by the disabled and
argument-sensitive drivers. Only the latter supplies the returned file. -/
namespace DriverPairFinish.Example
open LinkReference.Equivalence SystemLink.Meaning
open DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args)
open DriverStaticOpenFinish.Example
open DriverFinishTrace.Example (actual fixed options bytes base)
open DriverWitness (programOf)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 100000000

/-- e_entry, the relocated LEA and both RETs. -/
def Region (i : Nat) := (24 ≤ i ∧ i < 32) ∨ (4096 ≤ i ∧ i < 4105)

/-- Even a replacement section directory need not give whole-file
equality. Check the cut and the descriptor in the writer's image. -/
theorem preserved {out : ByteArray} (ext : LinkFinish.Extends file out)
    {i : Nat} (here : Region i) : out.data[i]? = file.data[i]? := by
  rcases ext with rfl | ⟨x,read,same⟩
  · rfl
  have bounds : 4105 ≤ x.cut ∧ x.identity = none := by
    rw [parsed_is] at read
    unfold parsed at read
    cases read
    exact ⟨by decide,rfl⟩
  have word : (Relr.Elf.Format.of file).word = 8 := by decide_cbv
  unfold Region at here
  apply same
  · omega
  · simp only [LinkFinish.directoryField,Relr.Elf.Format.tableField,Relr.Elf.Format.header,word]
    omega
  · simp [bounds.2]

/-- In particular the frame forbids changing any one of the high zero
bytes, or a displacement byte that was exempt from input copying. -/
theorem changed {i : Nat} (here : Region i) {v : UInt8} (diff : file.data[i]? ≠ some v) :
    ¬ LinkFinish.Extends file (LinkRoutes.store file (i,v)) := by
  have room : i < file.size := by
    rw [file_size]
    have size : length = 8544 := by kernel_rfl
    unfold Region at here
    omega
  intro ext
  exact diff ((preserved ext here).symm.trans (Array.getElem?_setIfInBounds_self_of_lt room))

def Entry (b : ByteArray) : Prop :=
  File.open b places.startup = .ok opened ∧
  (Case.mk (program.grown []) places opened).enters = true ∧
  Relr.Elf.number b 24 8 = 0x401000 ∧
  case.near (Relr.Elf.number b 24 8) 9 = some 4096 ∧
  b.extract 24 32 = ⟨#[0,16,64,0,0,0,0,0]⟩ ∧
  b.extract 4096 4105 = ⟨#[72,141,5,1,0,0,0,195,195]⟩

/-- Identify the prefinish image by uniqueness of the shared write.
No hypothesis about the result of either link or identify. -/
theorem returned :
    ∃ b, image.write = .ok b ∧ referenceFor (.driver "ld.bfd") files args = some b ∧
      (driven actual).write (programOf run) run ((),()) = some b ∧
      actual.identify run b = some b ∧
      (driven actual).finish (programOf run) ((),()) b = some b ∧
      LinkRoutes.Stage.link actual files args = some b ∧
      Shows program b ∧ ¬ Excused program ∧ Entry b := by
  obtain ⟨b,ref,made,read,num,enters⟩ := DriverEntryPair.output
  have eq := Option.some.inj (made.symm.trans (written run ((),())))
  subst b
  have chosen : (driven actual).select files args = some (programOf run) := by
    unfold driven LinkRoutes.Stage.inputs
    dsimp only [actual,DriverIdentifyCall.install,base]
    rw [DriverBuildIdPair.Example.loaded]
    rfl
  have id_ : actual.identify run file = some file := by
    change DriverIdentifyCall.call ((options run).buildId.map (bytes run)) file = some file
    rw [DriverBuildIdPair.Example.widthOff]
    rfl
  have write : (driven actual).write (programOf run) run ((),()) = some file := made
  have result := (DriverFinishTrace.lastCall chosen rfl rfl write).trans id_
  obtain ⟨_,right,_,_,no⟩ := DriverStaticOpenFinish.Example.replay
  refine ⟨file,?_,ref,write,id_,id_,result,right,no,read,enters,num,?_,?_,?_⟩
  · rw [file_is]; exact writes
  · rw [num]; decide_cbv
  · rw [file_extract]; decide_cbv
  · rw [file_extract]; decide_cbv

/-- An extra fixed-ID request still writes the good entry. It cannot
return that file, or any other, without a build-ID descriptor. -/
theorem rejected :
    ∃ b, (driven actual).write (programOf fixed) fixed ((),()) = some b ∧ Entry b ∧
      actual.identify fixed b = none ∧
      LinkRoutes.Stage.link actual files ("--build-id=0x01" :: args) = none := by
  obtain ⟨b,_,_,made,_,_,_,_,_,entry⟩ := returned
  have eq := Option.some.inj (made.symm.trans (written run ((),())))
  subst b
  obtain ⟨_,write,fail,result⟩ := DriverFinishTrace.Example.missing
  exact ⟨file,write,entry,fail,result⟩

#print axioms preserved
#print axioms changed
#print axioms returned
#print axioms rejected
end DriverPairFinish.Example
