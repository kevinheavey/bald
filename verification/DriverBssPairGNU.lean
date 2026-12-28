import DriverBssPair
import DriverPositiveExample

/-! Read the PT_LOADs of the actual ld.bfd examples. In the original
pair the RW tail includes alignment padding before the first atom and
before COMMON. The live PC32 pair provides a zero-length control. -/
namespace DriverBssPair.GNU
open SystemLink SystemLink.Meaning DriverBssBoundary DriverBssMemory
open LinkReference LinkReference.Equivalence LinkReference.Equivalence.DriverPositiveExample
open DriverRouteEvidence.Witness (args)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

private theorem byte (b : ByteArray) (i : Nat) : Short.byte b i = Relr.Elf.bytes b i := rfl
-- Read the checked packed bytes directly, including the zero extension.
-- Keeping the equality at function type also rewrites the fold in Short.num.
private theorem packed (b : ByteArray) (w : Nat)
    (h : ∀ p, Relr.Elf.bytes b p = w >>> (8*p) % 256) :
    Short.byte b = fun p => w >>> (8*p) % 256 :=
  funext fun p => (byte b p).trans (h p)

def ro : Short.Header := ⟨1,4,0,0x400000,288,288,4096⟩
def rx (n : Nat) : Short.Header := ⟨1,5,4096,0x401000,n,n,4096⟩
def rw (n : Nat) : Short.Header := ⟨1,6,8192,0x402000,2,n,4096⟩
def stack : Short.Header := ⟨0x6474e551,6,0,0,0,0,16⟩

/-- Compare file positions as well as both virtual addresses. A file
can have section metadata past the loaded bytes. -/
structure Output (b : ByteArray) (x : Image) (r : Short.Header) : Prop where
  load : r ∈ Short.loads b
  flags : r.flags = 6
  stored : x.layout.fileEnd = r.offset + r.stored
  directory : x.layout.fileEnd < b.size
  split : x.boundary "__bss_start" = r.address + r.stored
  stop : x.boundary "_end" = r.address + r.size

namespace OriginalPair
open Original
open LinkShared.Run (files)

private theorem rows : Short.headers own = [ro,rx 2,rw 24,stack] := by
  rw [← file_is]
  simp only [Short.headers,Short.num,packed file whole file_bytes]
  kernel_rfl

private theorem loads : Short.loads own = [ro,rx 2,rw 24] := by
  rw [Short.loads,rows]
  rfl

theorem output : Output own image (rw 24) := by
  refine ⟨by simp [loads],rfl,?_,?_,?_,?_⟩
  · kernel_rfl
  · rw [← file_is,file_size]; decide +kernel
  · decide_cbv
  · decide_cbv

private theorem kernelLoads : Short.Loads false own := by
  constructor
  · constructor
    · rw [← file_is]
      simp only [Short.num,packed file whole file_bytes]
      decide +kernel
    · rw [loads,← file_is,file_size]
      simp only [List.forall_mem_cons]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by simp⟩
    · rw [loads]
      decide +kernel
  · rw [rows]
    simp [ro,rx,rw,stack]
  · unfold Short.Visible
    rw [loads,← file_is]
    refine ⟨ro,by simp,?_⟩
    simp only [Short.num,packed file whole file_bytes]
    decide +kernel

private theorem openedStatic : File.open own (some (0,0)) = .ok opened := by
  have startup : places.startup = some (0,0) := by kernel_rfl
  rw [← startup]
  exact opens_own

/-- The loader result includes padding, even where there is no input
atom. No records are applied to the interval at startup. -/
theorem delivered :
    referenceFor (.driver "ld.bfd") files args = some own ∧
    File.open own (some (0,0)) = .ok case.file ∧
    Output own image (rw 24) ∧
    Memory own case (image.boundary "__bss_start") (image.boundary "_end") := by
  have t : Tail own (rw 24) 0x402002 22 := ⟨output.load,rfl,by decide,by decide⟩
  refine ⟨bfd.2.1,openedStatic,output,ok_sections,ok_guarded,ok_applied,?_,?_⟩
  · simp [ok_fillable,ok_bindable,ok_counted,ok_answerable]
  · rw [output.split,output.stop]
    intro a lo hi
    change 0x402002 ≤ a at lo
    change a < 0x402018 at hi
    have lt : a-0x402002 < 22 := by omega
    have off := ((content openedStatic t).2.2.2 _ lt).1
    have zero := fixed openedStatic t kernelLoads lt
    rw [Nat.add_sub_of_le lo] at off zero
    exact ⟨(Short.access_header kernelLoads output.load
      (show (rw 24).address ≤ a from Nat.le_trans (by decide : 0x402000 ≤ 0x402002) lo) hi).trans rfl,
      off,zero⟩

theorem atoms :
    Kept case 2 0x402008 ∧ (case.data 2).size = 1 ∧ case.holds 2 0x402008 = true ∧
    Kept case 6 0x402010 ∧ (case.data 6).size = 8 ∧ case.holds 6 0x402010 = true := by
  have one : Kept case 2 0x402008 := by
    constructor
    · rw [present_is]; decide +kernel
    all_goals kernel_rfl
  have eight : Kept case 6 0x402010 := by
    constructor
    · rw [present_is]; decide +kernel
    all_goals kernel_rfl
  have small : (case.data 2).size = 1 := by kernel_rfl
  have large : (case.data 6).size = 8 := by kernel_rfl
  refine ⟨one,small,holds openedStatic one (h := rw 24) ?_,
    eight,large,holds openedStatic eight (h := rw 24) ?_⟩
  · rw [small]; exact ⟨output.load,rfl,by decide,by decide⟩
  · rw [large]; exact ⟨output.load,rfl,by decide,by decide⟩

/-- The shortest straddling range uses the last byte from b.o and the
first byte of padding. The latter alone still has a zero witness. -/
theorem crossing : Short.byte own 8193 = 6 ∧
    opened.view.zeros opened.bytes 0x402002 1 = true ∧
    opened.view.zeros opened.bytes 0x402001 2 = false := by
  have t : Tail own (rw 24) 0x402002 1 := ⟨output.load,rfl,by decide,by decide⟩
  exact ⟨by rw [← file_is,byte,file_bytes]; kernel_rfl,(content openedStatic t).2.1,
    straddles openedStatic output.load (by decide) (by decide) (by decide) (by decide)⟩

#print axioms delivered
#print axioms atoms
#print axioms crossing
end OriginalPair

namespace Relocated
open PC

theorem emptyTail :
    referenceFor (.driver "ld.bfd") files args = some own ∧
    Output own image (rw 2) ∧
    ∀ r a n, Tail own r a n → n = 0 := by
  have rows : Short.headers own = [ro,rx 9,rw 2,stack] := by
    rw [← file_is]
    simp only [Short.headers,Short.num,packed file whole file_bytes]
    kernel_rfl
  have loads : Short.loads own = [ro,rx 9,rw 2] := by rw [Short.loads,rows]; rfl
  refine ⟨bfd.2.1,⟨by simp [loads],rfl,by kernel_rfl,by rw [← file_is,file_size]; decide +kernel,
    by decide_cbv,by decide_cbv⟩,?_⟩
  intro r a n t
  have mem := t.load
  rw [loads] at mem
  have eq : r.stored = r.size := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  have := t.lo
  have := t.hi
  omega

#print axioms emptyTail
end Relocated
end DriverBssPair.GNU
