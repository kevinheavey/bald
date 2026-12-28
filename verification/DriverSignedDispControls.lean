import DriverSignedDispImage
import DriverPositiveExampleControls

/-! The live GNU pair and four changes to just its RELA addend. -/
namespace LinkReference.Equivalence.DriverSignedDisp.Controls
open SystemLink DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 100000000

def row (a : Int) : Reloc := ⟨3,2,2,a,none,none⟩

-- All addends use the same binding and placement.
private theorem binding :
    image.resolverAt[key image 0 (row (-4))]? = none ∧
    image.plan.dynamic (key image 0 (row (-4))) = false ∧
    image.plan.place (key image 0 (row (-4))) = .inside 1 1 0 ∧
    image.layout.located[(1,1)]? = some 0x401008 :=
  ⟨by decide_cbv,by kernel_rfl,by kernel_rfl,by decide_cbv⟩

/-- Use the actual source contribution, binding and locations. Compare the
writer payload with the four bytes in the returned static executable. -/
theorem live :
    let f := image.fieldOf 0 (row (-4)) pc
    image.plan.atoms[0]!.data.relocs[0]? = some (row (-4)) ∧
    image.layout.offsets[0]! + (row (-4)).offset = 4099 ∧
    f.addr = 0x401003 ∧ f.value = 1 ∧ f.rule.holds f.value = true ∧
    Relr.Elf.number first 67 4 = 0 ∧
    (referenceFor .gnu files args).map (fun b => b.extract 4099 4103) =
      some (payload image.machine f.rule own 4099 f.value) := by
  have size : image.plan.atoms[0]!.data.size = 8 := by kernel_rfl
  have off : image.layout.offsets[0]! + (row (-4)).offset = 4099 := by kernel_rfl
  have layout : LayoutBounds 0x401000 image.plan.atoms[0]!.data.size 0x401008 1 (-4) (-4) := by
    rw [size]
    exact inImage (base := 0x401000) (span := 9) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨direct,fixed,bound,target⟩ := binding
  have h := field (x := image) (r := row (-4)) (i := 0) (file := 1) (section_ := 1)
    (sym := 0) image_machine rfl rfl direct fixed bound
    (by kernel_rfl) target (by decide) layout (by rw [size]; decide)
    (by decide) (by decide) own
  obtain ⟨_,addr,val,ok,bytes,_⟩ := h
  refine ⟨by kernel_rfl,off,addr,val,ok,patched.1,?_⟩
  rw [off] at bytes
  rw [bytes,refers,← file_is]
  apply congrArg some
  apply ByteArray.ext
  change (file.extract 4099 4103).data = _
  rw [file_extract]
  kernel_rfl

/-- S - P is five in this layout. Recompute the field for any addend. -/
private theorem changed (a : Int) :
    (image.fieldOf 0 (row a) pc).value = reduce .signed (5+a) 8 := by
  rw [value 0 image_machine rfl]
  have s : image.symbol (key image 0 (row a)) = 0x401008 := by
    change image.symbol (key image 0 (row (-4))) = _
    obtain ⟨direct,fixed,bound,target⟩ := binding
    unfold Image.symbol
    rw [direct]
    simp only [fixed,Bool.not_false,ite_true,Image.defined,bound,target,Option.getD_some,image_machine]
    rfl
  have p : image.layout.atoms[0]! = 0x401000 := by kernel_rfl
  rw [s,p]
  congr 1
  change (0x401008 : Int) + a - 0x401003 = _
  omega

/-- Both ends overwrite a nonzero old word. Check the little-endian bytes
and the first failing addend on each side, with identical placement. -/
theorem edges :
    let v := fun a => (image.fieldOf 0 (row a) pc).value
    pc.holds (v (-2147483653)) = true ∧
    payload .x86 pc own 4099 (v (-2147483653)) = ⟨#[0,0,0,128]⟩ ∧
    pc.holds (v 2147483642) = true ∧
    payload .x86 pc own 4099 (v 2147483642) = ⟨#[255,255,255,127]⟩ ∧
    pc.holds (v (-2147483654)) = false ∧ pc.holds (v 2147483643) = false := by
  dsimp only
  simp only [changed,payload,show pc.width = 4 from rfl,insert]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms live
#print axioms edges
end LinkReference.Equivalence.DriverSignedDisp.Controls
