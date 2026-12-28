import DriverFieldRangeImages

/-! Relocation-only perturbations of the pair. Keep the input and file
offset fixed. Move P+4 to 2^32 and vary the virtual definition address.
These lookup tables need not constitute whole executable layouts. -/
namespace LinkReference.Equivalence.DriverFieldRange.Controls
open SystemLink CoreLink.Patch DriverSignedDisp DriverPatchRead DriverPositiveExample
open DriverSignedDisp.Controls (row)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable def moved (dst : Nat) : Image :=
  let l := PC.image.layout
  { PC.image with layout := { l with
    atoms := l.atoms.set! 0 0xfffffff9
    located := l.located.insert (1,1) dst } }

def site (dst : Nat) : Site := ⟨0xfffffff9,4096,dst,0⟩

theorem direct {dst : Nat} (small : dst < 2^64) :
    Direct (moved dst) 0 (row (-4)) (site dst) := by
  have h := textDirect
  refine ⟨h.arch,h.kind,h.ordinary,h.direct,h.fixed,
    ⟨1,1,?_,?_⟩,?_,h.offset,h.room,small⟩
  · change PC.image.plan.place (key PC.image 0 (row (-4))) = .inside 1 1 0
    kernel_rfl
  · change (PC.image.layout.located.insert (1,1) dst)[(1,1)]? = some dst
    rw [Std.HashMap.getElem?_insert_self]
  · change (PC.image.layout.atoms.set! 0 0xfffffff9)[0]? = some 0xfffffff9
    kernel_rfl

def Reads (dst : Nat) (v : Int) (bytes : ByteArray) : Prop :=
  let r := row (-4)
  (site dst).Fits r ∧ pc.holds ((moved dst).fieldOf 0 r pc).value = true ∧
  ∀ b : ByteArray, 4104 ≤ b.size →
    let out := replay (moved dst) 0 r b
    out.extract 4099 4103 = bytes ∧ signed out 4099 = v ∧
    (4294967296 : Int) + signed out 4099 = dst

private theorem reads {dst : Nat} {v : Int} {bytes : ByteArray}
    (lo : 0x80000000 ≤ dst) (hi : dst ≤ 0x17fffffff)
    (diff : (dst : Int) - 4294967296 = v)
    (encoded : Machine.x86.store 4 (word 4 v) = bytes) : Reads dst v bytes := by
  have h := direct (dst := dst) (by omega)
  have delta : (site dst).delta (row (-4)) = v := by
    change (dst : Int) + -4 - 4294967292 = v
    exact (Int.add_sub_assoc _ _ _).trans diff
  have fit : (site dst).Fits (row (-4)) := by rw [range,delta]; omega
  refine ⟨fit,((lossless h).mp fit).2,?_⟩
  intro b enough out
  have size : (moved dst).plan.atoms[0]!.data.size = 8 := by
    change PC.image.plan.atoms[0]!.data.size = 8
    kernel_rfl
  have full : (site dst).fileBase + (moved dst).plan.atoms[0]!.data.size ≤ b.size := by
    rw [size]
    exact enough
  obtain ⟨slice',decoded⟩ := replay_read h fit b full
  rw [delta] at slice' decoded
  exact ⟨slice'.trans encoded,decoded,(effective h rfl b full).mp fit⟩

theorem negative : Reads 0xfffffff0 (-16) ⟨#[240,255,255,255]⟩ :=
  reads (by decide) (by decide) (by decide) (by kernel_rfl)

theorem endpoints :
    Reads 0x80000000 (-2147483648) ⟨#[0,0,0,128]⟩ ∧
    Reads 0x17fffffff 2147483647 ⟨#[255,255,255,127]⟩ :=
  ⟨reads (by decide) (by decide) (by decide) (by kernel_rfl),
   reads (by decide) (by decide) (by decide) (by kernel_rfl)⟩

def Rejected (dst : Nat) : Prop :=
  ¬ (site dst).Fits (row (-4)) ∧
  pc.holds ((moved dst).fieldOf 0 (row (-4)) pc).value = false ∧
  ∀ out : ByteArray, (4294967296 : Int) + signed out 4099 ≠ dst

private theorem reject {dst : Nat} (small : dst < 2^33)
    (outside : dst < 0x80000000 ∨ 0x17fffffff < dst) : Rejected dst := by
  have delta : (site dst).delta (row (-4)) = (dst : Int) - 4294967296 := by
    change (dst : Int) + -4 - 4294967292 = _
    exact Int.add_sub_assoc _ _ _
  have bad : ¬ (site dst).Fits (row (-4)) := by rw [range,delta]; omega
  have check := guard (direct (dst := dst) (by omega)) (by rw [delta]; omega)
  refine ⟨bad,Bool.eq_false_iff.mpr (mt check.mp bad),?_⟩
  intro out eq
  apply bad
  apply necessary _ _ out
  change (4294967292 : Int) + signed out 4099 - -4 = dst
  rw [Int.sub_eq_add_neg, Int.add_right_comm]
  exact eq

theorem rejected : Rejected 0x7fffffff ∧ Rejected 0x180000000 :=
  ⟨reject (by decide) (by decide),reject (by decide) (by decide)⟩

#print axioms negative
#print axioms endpoints
#print axioms rejected
end LinkReference.Equivalence.DriverFieldRange.Controls
