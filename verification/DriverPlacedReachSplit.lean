import DriverPlacedReachGNU
import DriverFieldRangeImages

/-! The selected writable definition, followed by boundary controls on
modified placement tables. Only the first layout is a prepare result. -/
namespace LinkReference.Equivalence.DriverPlacedReach.Split
open SystemLink CoreLink.Patch DriverSignedDisp DriverPatchRead DriverFieldRange
open DriverSignedDisp.Controls (row)
open DriverGnuDomain.DataSplit (image inputs prepares)
open DriverRouteEvidence.Witness (o1)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def rx : Segment := ⟨1,5,4096,0x401000,9,9,4096,0x401000⟩
def rwData : Segment := ⟨1,6,8192,0x402000,2,2,4096,0x402000⟩

theorem live : Placed image 0 4 (row (-4)) dataSite rx rwData := by
  refine ⟨dataDirect,rfl,by decide +kernel,by decide +kernel,?_,by kernel_rfl,
    by kernel_rfl,by decide +kernel,⟨?_,rfl⟩,⟨?_,rfl⟩,by decide +kernel,
    by decide,by decide +kernel⟩
  · exact Array.mem_of_getElem? (i := 0) (by kernel_rfl)
  · exact Array.mem_of_getElem? (i := 1) (by kernel_rfl)
  · exact Array.mem_of_getElem? (i := 2) (by kernel_rfl)

/-- Both output sections have room to grow to a full page. -/
def limits : List Limit := [⟨.code,4096,1⟩,⟨.data,4096,1⟩]

theorem run : Run image rx rwData 4096 .code limits := by
  have textSize := collected (p := image.plan) (u := image.layout.sections[0]!)
    (ids := [0,3]) (extra := 0) (limit := 4096)
    (by simp; decide +kernel) (by kernel_rfl) (by kernel_rfl) (by decide +kernel)
  have dataSize := collected (p := image.plan) (u := image.layout.sections[1]!)
    (ids := [1,4]) (extra := 0) (limit := 4096)
    (by simp; decide +kernel) (by kernel_rfl) (by kernel_rfl) (by decide +kernel)
  refine ⟨[],[image.layout.sections[0]!,image.layout.sections[1]!],
    image.layout.sections.toList.drop 2,by kernel_rfl,?_⟩
  unfold limits
  simp only [Packed]
  exact ⟨by kernel_rfl,by kernel_rfl,textSize.1,by decide +kernel,by kernel_rfl,
    by kernel_rfl,by kernel_rfl,dataSize.1,by decide +kernel,by kernel_rfl,
    by kernel_rfl⟩

theorem writable :
    SystemLink.prepare o1 inputs = .ok image ∧
    image.fields = #[image.fieldOf 0 (row (-4)) pc] ∧
    dataSite.Fits (row (-4)) ∧
    ∀ buf : ByteArray, 4105 ≤ buf.size →
      Written image 0 (row (-4)) dataSite buf ∧
      signed (replay image 0 (row (-4)) buf) 4099 = 0xffa := by
  obtain ⟨fit,write⟩ := live.fromSections (by decide) run (by decide)
  refine ⟨prepares,by kernel_rfl,fit,?_⟩
  intro buf full
  have w := write buf full
  have read := w.2.2.2.2.2.2.1
  rw [w.2.1] at read
  exact ⟨w,read.trans (by decide)⟩

theorem witness : ∃ buf : ByteArray, buf.size = 8194 ∧
    Written image 0 (row (-4)) dataSite buf ∧
    signed (replay image 0 (row (-4)) buf) 4099 = 4090 := by
  let buf : ByteArray := ⟨Array.replicate 8194 255⟩
  have sz : buf.size = 8194 := by simp [buf,ByteArray.size]
  exact ⟨buf,sz,writable.2.2.2 buf (by omega)⟩

/- Keep the RX LOAD and place the RW LOAD exactly 2 GiB after it.
Move the selected byte to the end of RW, varying its preceding padding.
These controls exercise field lookup and LOAD geometry only. -/
def far : Nat := 0x401000 + 2^31
def data (n : Nat) : Segment := ⟨1,6,8192,far,n+1,n+1,4096,far⟩
def site (n : Nat) : Site := ⟨0x401000,4096,far+n,0⟩

noncomputable def moved (n : Nat) : Image :=
  let l := image.layout
  { image with layout := { l with
    atoms := l.atoms.set! 4 (far+n)
    offsets := l.offsets.set! 4 (8192+n)
    located := l.located.insert (1,2) (far+n)
    segments := l.segments.set! 2 (data n) } }

theorem control {n : Nat} (small : far+n < 2^64) :
    Placed (moved n) 0 4 (row (-4)) (site n) rx (data n) := by
  have h := live
  refine ⟨⟨h.arch,h.kind,h.ordinary,h.direct,h.fixed,⟨1,2,rfl,?_⟩,
    rfl,rfl,h.room,small⟩,rfl,h.caller,h.provider,h.live,
    h.selected,rfl,h.inside,⟨?_,rfl⟩,⟨?_,rfl⟩,h.mapped,h.translation,?_⟩
  · change (image.layout.located.insert (1,2) (far+n))[(1,2)]? = some (far+n)
    rw [Std.HashMap.getElem?_insert_self]
  · exact Array.mem_of_getElem? (i := 1) (rfl)
  · exact Array.mem_of_getElem? (i := 2) (rfl)
  · change far ≤ far+n ∧ far+n+1 ≤ far+(n+1)
    omega

theorem sharp :
    (data 6).addr + (data 6).memsz = rx.addr + 2^31 + (row (-4)).offset + 4 ∧
    (site 6).Fits (row (-4)) ∧
    (moved 6 |>.fieldOf 0 (row (-4)) pc).value = 2147483647 ∧
    (data 7).addr + (data 7).memsz = rx.addr + 2^31 + (row (-4)).offset + 4 + 1 ∧
    ¬ (site 7).Fits (row (-4)) ∧
    pc.holds ((moved 7).fieldOf 0 (row (-4)) pc).value = false ∧
    ∀ out : ByteArray, (0x401007 : Int) + signed out 4099 ≠ far+7 := by
  have yes := control (n := 6) (by decide)
  have no := control (n := 7) (by decide)
  have fits := (growth live (extra := 2^31 + 7 - 4098)
    (by decide) (by decide) yes (by decide) (by decide)).2
  have fails : ¬ (site 7).Fits (row (-4)) := by rw [range]; decide
  have value := ((lossless yes.toDirect).mp fits).1
  refine ⟨rfl,fits,value.trans (by decide),rfl,fails,?_,?_⟩
  · exact Bool.eq_false_iff.mpr fun ok => fails ((guard no.toDirect (by decide)).mp ok)
  · intro out eq
    apply fails
    apply necessary _ _ out
    change (0x401003 : Int) + signed out 4099 - (-4) = ↑(far+7)
    omega

/-- Reverse the order. The caller has a trailing ret byte, so the
combined span can exceed 2 GiB by one even at the negative endpoint. -/
def lowData : Segment := ⟨1,6,4096,0x401000,2,2,4096,0x401000⟩
def highCode : Segment := ⟨1,5,8192,far-4096,4097,4097,4096,far-4096⟩
def back : Site := ⟨far-7,8192+4089,0x401000,0⟩

noncomputable def reversed : Image :=
  let l := image.layout
  { image with layout := { l with
    atoms := (l.atoms.set! 4 back.dst).set! 0 back.src
    offsets := (l.offsets.set! 4 4096).set! 0 back.fileBase
    located := l.located.insert (1,2) back.dst
    segments := (l.segments.set! 1 lowData).set! 2 highCode } }

theorem negative : back.Fits (row (-4)) ∧
    (reversed.fieldOf 0 (row (-4)) pc).value = -2147483648 ∧
    ∀ buf : ByteArray, 12289 ≤ buf.size → Written reversed 0 (row (-4)) back buf := by
  have h := live
  have placed : Placed reversed 0 4 (row (-4)) back highCode lowData := by
    refine ⟨⟨h.arch,h.kind,h.ordinary,h.direct,h.fixed,⟨1,2,by kernel_rfl,?_⟩,
      by kernel_rfl,by kernel_rfl,h.room,by decide⟩,rfl,h.caller,h.provider,h.live,
      h.selected,by kernel_rfl,h.inside,⟨?_,rfl⟩,⟨?_,rfl⟩,by decide +kernel,
      by decide,by decide +kernel⟩
    · change (image.layout.located.insert (1,2) back.dst)[(1,2)]? = some back.dst
      rw [Std.HashMap.getElem?_insert_self]
    · exact Array.mem_of_getElem? (i := 2) (by kernel_rfl)
    · exact Array.mem_of_getElem? (i := 1) (by kernel_rfl)
  have fit := placed.backward (by decide) (by decide +kernel)
  exact ⟨fit,((lossless placed.toDirect).mp fit).1.trans (by decide),placed.write fit⟩

#print axioms negative
#print axioms writable
#print axioms witness
#print axioms control
#print axioms sharp
end LinkReference.Equivalence.DriverPlacedReach.Split
