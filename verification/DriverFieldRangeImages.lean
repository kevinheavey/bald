import DriverFieldRange
import DriverSignedDispControls
import DriverDataSplitLayout

/-! The same live row against two different providers. The first replay
is compared with returned reference bytes. The second starts from the
placed reference image, without requiring a finished file. -/
namespace LinkReference.Equivalence.DriverFieldRange
open SystemLink CoreLink.Patch DriverSignedDisp DriverPatchRead
open DriverSignedDisp.Controls (row)
open DriverPositiveExample
open DriverGnuDomain hiding pc pair
open DriverRouteEvidence.Witness (args o1)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 100000000

def text : Site := ⟨0x401000,4096,0x401008,0⟩
def dataSite : Site := ⟨0x401000,4096,0x402001,0⟩

theorem textDirect : Direct PC.image 0 (row (-4)) text := by
  exact ⟨PC.image_machine,rfl,rfl,
    by rw [show PC.image.resolverAt = {} by kernel_rfl, Std.HashMap.getElem?_empty],
    by kernel_rfl,
    ⟨1,1,by kernel_rfl,by decide_cbv⟩,by kernel_rfl,by kernel_rfl,
    by decide +kernel,by decide⟩

theorem dataDirect : Direct DataSplit.image 0 (row (-4)) dataSite := by
  exact ⟨by kernel_rfl,rfl,rfl,
    by rw [show DataSplit.image.resolverAt = {} by kernel_rfl, Std.HashMap.getElem?_empty],
    by kernel_rfl,
    ⟨1,2,by kernel_rfl,by decide_cbv⟩,DataSplit.placed.2.2.1,by kernel_rfl,
    by decide +kernel,by decide⟩

/-- The file and virtual offsets are obtained independently. -/
def Applied (x : Image) (target : Nat) (v : Int) : Prop :=
  let r := row (-4)
  let f := x.fieldOf 0 r pc
  x.plan.atoms[0]!.data.relocs[0]? = some r ∧
  x.layout.offsets[f.atom]! + f.reloc.offset = 4099 ∧
  f.addr = 0x401003 ∧ x.symbol (key x 0 r) = target ∧
  f.value = v ∧ f.rule.holds f.value = true ∧
  ∀ b : ByteArray, 4104 ≤ b.size →
    let out := replay x 0 r b
    out.extract 4099 4103 = Machine.x86.store 4 (word 4 v) ∧
    signed out 4099 = v ∧ (f.addr : Int) + 4 + signed out 4099 = target

theorem applied {x : Image} {dst : Nat} {v : Int}
    (h : Direct x 0 (row (-4)) ⟨0x401000,4096,dst,0⟩)
    (live : x.plan.atoms[0]!.data.relocs[0]? = some (row (-4)))
    (size : x.plan.atoms[0]!.data.size = 8)
    (back : 0x401007 ≤ dst + 2147483648) (front : dst ≤ 0x401007 + 2147483647)
    (number : (dst : Int) - 0x401007 = v) : Applied x dst v := by
  let s : Site := ⟨0x401000,4096,dst,0⟩
  have fit : s.Fits (row (-4)) := (distances s (r := row (-4)) rfl).mpr ⟨back,front⟩
  have delta : s.delta (row (-4)) = v := by
    change (dst : Int) + -4 - 0x401003 = v
    exact (Int.add_sub_assoc _ _ _).trans number
  obtain ⟨_,addr,pos,symbol,_⟩ := coordinates h
  obtain ⟨val,ok⟩ := (lossless h).mp fit
  refine ⟨live,pos,addr,symbol,val.trans delta,ok,?_⟩
  intro b enough out
  have full : s.fileBase + x.plan.atoms[0]!.data.size ≤ b.size := by rw [size]; exact enough
  obtain ⟨bytes,decoded⟩ := replay_read h fit b full
  refine ⟨?_,decoded.trans delta,?_⟩
  · rw [← delta]
    exact bytes
  · rw [addr]
    exact (effective h rfl b full).mp fit

private theorem returned (b : ByteArray)
    (bytes : b.extract 4099 4103 = DriverCopyGaps.payload b 4099 1) :
    signed b 4099 = 1 := by
  have read := slice (DriverCopyGaps.width b 4099 1) (p := 4099) bytes
    (off := 0) (by decide)
  have decoded := (encode (x := 1) (by decide) b 4099).2.2.2
  rw [show reduce .signed 1 8 = 1 by decide] at decoded
  exact read.trans decoded

theorem pair : DriverGnuDomain.Domain PC.files args ∧
    referenceFor (.driver "ld.bfd") PC.files args = some PC.own ∧
    PC.image.fields = #[PC.image.fieldOf 0 (row (-4)) pc] ∧
    Applied PC.image 0x401008 1 ∧ signed PC.own 4099 = 1 ∧
    (0x401003 : Int) + 4 + signed PC.own 4099 = 0x401008 := by
  obtain ⟨live,_,_,val,_,_,bytes⟩ := DriverSignedDisp.Controls.live
  have a := applied textDirect live (by kernel_rfl) (by decide) (by decide) (v := 1) (by decide)
  rw [PC.refers,Option.map_some,Option.some.injEq,val,PC.image_machine] at bytes
  change PC.own.extract 4099 4103 = DriverCopyGaps.payload PC.own 4099 1 at bytes
  have actual := returned PC.own bytes
  exact ⟨DriverGnuDomain.pc,PC.bfd.2.1,by kernel_rfl,a,actual,by rw [actual]; decide⟩

theorem splitData : DriverGnuDomain.Domain DataSplit.files args ∧
    SystemLink.prepare o1 DataSplit.inputs = .ok DataSplit.image ∧
    DataSplit.CrossFile DataSplit.program ∧ DataSplit.Placed DataSplit.image ∧
    DataSplit.image.fields = #[DataSplit.image.fieldOf 0 (row (-4)) pc] ∧
    Applied DataSplit.image 0x402001 0xffa :=
  ⟨DataSplit.member,DataSplit.prepares,DataSplit.crossFile,DataSplit.placed,by kernel_rfl,
    applied dataDirect (by kernel_rfl) (by kernel_rfl) (by decide) (by decide) (by decide)⟩

/-- A common buffer satisfying both replay premises, with a nonzero
old word. Neither readback implication is vacuous. -/
theorem different : ∃ b : ByteArray, b.size = 4104 ∧
    signed (replay PC.image 0 (row (-4)) b) 4099 = 1 ∧
    signed (replay DataSplit.image 0 (row (-4)) b) 4099 = 0xffa := by
  let b : ByteArray := ⟨Array.replicate 4104 255⟩
  have len : b.size = 4104 := by simp [b,ByteArray.size]
  have room := Nat.le_of_eq len.symm
  obtain ⟨_,_,_,⟨_,_,_,_,_,_,first⟩,_⟩ := pair
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,second⟩ := splitData
  exact ⟨b,len,(first b room).2.1,(second b room).2.1⟩

#print axioms different
#print axioms applied
#print axioms pair
#print axioms splitData
end LinkReference.Equivalence.DriverFieldRange
