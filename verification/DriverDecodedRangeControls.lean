import DriverDecodedRange
import DriverDomainByteControls
import DriverGnuDomainExamples
import DriverPositiveExampleImage
import DriverPositiveExampleValid

/-! GNU as caller, its selected reference image, and raw mutations.
A failed companion check is not a claim about a linker diagnostic. -/
namespace LinkReference.Equivalence.DriverDecodedRange.Controls
open DriverPositiveExample.PC DriverGnuDomain
open DriverFieldRange SystemLink Relr.Elf.Objects

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option cbv.maxSteps 100000000

theorem accepted : check first 1 = true ∧ addend first 168 = -4 := by
  decide +kernel

section
-- Decode all three directories with the checked byte reads. Leave only the
-- surviving row checks for kernel reduction on the original fixture.
attribute [local cbv_opaque] ByteArray.set! checkRows
attribute [local cbv_eval] ByteArray.size_set! DriverDomainByteControls.setByte
attribute [local cbv_eval ←] Short.num_eq

/-- The symbol table has three slots. A one-past symbol, a link to
.strtab and a field crossing the text end pass regular independently. -/
theorem rejected :
    (regular (first.set! 180 3) = true ∧ check (first.set! 180 3) 1 = false) ∧
    (regular (first.set! 416 6) = true ∧ check (first.set! 416 6) 1 = false) ∧
    (regular (first.set! 168 5) = true ∧ check (first.set! 168 5) 1 = false) := by
  rw [← one_is]
  cbv
  rw [one_is]
  decide +kernel

end

/-- Two raw RELA records. The first writes
[4,8), the second starts at zero or one. Exercise both signed extremes. -/
def twoRows (off : UInt8) : ByteArray :=
  ⟨#[4,0,0,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,128,
    off,0,0,0,0,0,0,0,2,0,0,0,1,0,0,0,255,255,255,255,255,255,255,127]⟩

theorem adjacent :
    checkRows (twoRows 0) 8 3 [0,24] = true ∧
    (DriverDomainRela.decode (twoRows 0) 0).addend = -2^63 ∧
    (DriverDomainRela.decode (twoRows 0) 24).addend = 2^63-1 := by
  decide +kernel

theorem overlap : checkRows (twoRows 1) 8 3 [0,24] = false := by
  decide +kernel

/-- Even an accepted row pair need not be reachable. Put S at P for
the first row. No four output bytes can absorb its minimum addend. -/
theorem unreachable (out : ByteArray) :
    let site : Site := ⟨0,0,4,0⟩
    let r := DriverDomainRela.decode (twoRows 0) 0
    (site.place r : Int) + DriverPatchRead.signed out (site.pos r) - r.addend ≠ site.target := by
  intro site r eq
  have fit := necessary site r out eq
  rw [DriverFieldRange.range] at fit
  have delta : site.delta r = -2^63 := by
    unfold Site.delta
    rw [show r.addend = -2^63 from adjacent.2.1]
    rfl
  omega

def pc32 : Reloc := ⟨3,2,2,-4,none,none⟩

theorem selectedFile : program.link.source.files[0]? = some a := by kernel_rfl
theorem sourceRead : ∃ f, Selected a a f := by
  have bytes : a.bytes = first := one_is
  have read : ObjectFile.read a.path a.bytes = .ok a := by rw [bytes]; exact read_a
  have fit : ¬ Unfit a.bytes := DriverPositiveExample.relocated.fit
  obtain ⟨f,old,good,h⟩ := SystemLink.Reader.retained_of_fit
    (bad := Malformed a.bytes) read rfl fit
  let reader : System.Reader := ⟨DriverRouteEvidence.Witness.j1.finish,DriverRouteEvidence.Witness.o1⟩
  have same : Finish.bound reader.finish (Resolved.plain reader.options a) = a := by unfold reader; kernel_rfl
  refine ⟨f,read,rfl,old,good,h,rfl,rfl,rfl,rfl,rfl,reader,?_⟩
  rw [same]
  exact ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl,rfl,fun _ _ h => h⟩

/-- Nonempty application to the actual selected PC32, at atom zero.
The target is one byte beyond the end of the field. -/
theorem live :
    ∃ f s, Selected a a f ∧ f.sections[1]? = some s ∧
      Safe a a f s image.plan.atoms[0]!.data ∧
      image.plan.atoms[0]!.data.relocs[0]? = some pc32 ∧
      Valid a a f s image.plan.atoms[0]!.data 0 pc32 := by
  obtain ⟨f,h⟩ := sourceRead
  have reg : regular a.bytes = true := by rw [show a.bytes = first from one_is]; exact caller
  have ok : check a.bytes 1 = true := by rw [show a.bytes = first from one_is]; exact accepted.1
  have slot : a.sections[1]? = some image.plan.atoms[0]!.data := by kernel_rfl
  have alloc : image.plan.atoms[0]!.data.alloc = true := by kernel_rfl
  obtain ⟨s,at_,_,safe⟩ := DriverDecodedRange.selected reg h slot (.inl alloc) ok
  have row : image.plan.atoms[0]!.data.relocs[0]? = some pc32 := by kernel_rfl
  exact ⟨f,s,h,at_,safe,row,safe.valid 0 pc32 row⟩

def textSite : Site := ⟨0x401000,4096,0x401008,0⟩

/-- Reach is derived for this placement, with arbitrary original bytes. -/
theorem recovered (b : ByteArray) (full : 4104 ≤ b.size) :
    (0x401007 : Int) + DriverPatchRead.signed (replay image 0 pc32 b) 4099 = 0x401008 := by
  obtain ⟨_,_,_,_,safe,entry,_⟩ := live
  obtain ⟨p,hp,_,recover⟩ := placement (x := image) (i := 0) (site := textSite) safe entry
    (by decide_cbv) (by decide_cbv) (by kernel_rfl)
    ⟨1,1,by kernel_rfl,by decide_cbv⟩ (by kernel_rfl) (by kernel_rfl) (by decide)
  obtain ⟨q,hq,_,off,_,a⟩ := (safe.valid 0 pc32 entry).origin
  have eq : p = q := by
    exact Option.some.inj (hp.symm.trans hq)
  subst p
  rw [← off,← a] at recover
  have result := (recover b full).mp (by decide +kernel)
  change (0x401003 : Int) + DriverPatchRead.signed (replay image 0 pc32 b) 4099 -
    (-4) = 0x401008 at result
  omega

#print axioms accepted
#print axioms rejected
#print axioms adjacent
#print axioms overlap
#print axioms unreachable
#print axioms selectedFile
#print axioms sourceRead
#print axioms live
#print axioms recovered
end LinkReference.Equivalence.DriverDecodedRange.Controls
