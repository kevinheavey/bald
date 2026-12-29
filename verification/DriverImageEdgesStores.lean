import DriverPatchRead
import DriverProductionObserveCalls
import DriverOpenStatic

/-! The four input-job stores may overwrite earlier bytes. Only these four
positions need protection through the rest of the serial writer. -/
namespace LinkReference.Equivalence.DriverImageEdges
open LinkRoutes DriverProductionObserve SystemLink
set_option maxRecDepth 16384

def delta (src dst : Nat) : Int := (dst : Int) - 4 - (src + 3 : Nat)

def encoded (v : Int) : ByteArray := Machine.x86.store 4 (CoreLink.Patch.word 4 v)

def Separate (p : Nat) (ws : Stores) : Prop :=
  ∀ z ∈ ws, z.1 < p ∨ p+4 ≤ z.1

theorem readWord {b : ByteArray} {p : Nat} {v : Int} {later : Stores}
    (room : p+4 ≤ b.size) (fit : -2^31 ≤ v ∧ v < 2^31) (safe : Separate p later) :
    let out := write b (DriverWriters.emit p (encoded v).data.toList ++ later)
    Relr.Elf.number out p 4 = CoreLink.Patch.word 4 v := by
  have h := DriverPatchRead.publish b p v later room fit safe
  have same : DriverCopyGaps.payload b p v = encoded v := by
    unfold DriverCopyGaps.payload encoded
    exact congrArg (Machine.x86.store 4) (DriverSignedDisp.insert b p v)
  rw [same] at h
  let out := write b (DriverWriters.emit p (encoded v).data.toList ++ later)
  have bound := (Relr.Elf.Metadata.number_octets out p 4).1
  change ((Relr.Elf.number out p 4 : Int)+2147483648) % 4294967296 - 2147483648 = v at h
  change Relr.Elf.number out p 4 < 4294967296 at bound
  change Relr.Elf.number out p 4 = (v % 4294967296).toNat
  omega

variable {T : Types} {ε G P R D L : Type} {r : Sites T ε G P R D L}
  {calls : Calls T} {x us} {prep : DriverProductionObserve.Prepared calls x us} {a : R} {d : D}

/-- The actual input job may emit the instruction in a larger contiguous
write. No equation on the final byte array is needed. -/
def Patch (o : Output r prep a d) (p : Nat) (v : Int) : Prop :=
  ∃ pre post, o.jobs.one.inputs = pre ++ DriverWriters.emit p (encoded v).data.toList ++ post ∧
    Separate p (post ++ o.jobs.one.notes ++ o.jobs.four ++ o.jobs.five)

/-- Inputs to the scalar PC32 path. The returned u32 is taken from the
low bits of the wrapping i64 subtraction. The range check is justified
separately by the text extent. -/
def Scalar (o : Output r prep a d) (p src dst : Nat) : Prop :=
  ∃ (pre post : Stores) (w : Nat),
    w = ((((dst : Int) + (-4)) % 2^64 - (src + 3 : Nat)) % 2^64).toNat ∧
    o.jobs.one.inputs = pre ++ DriverWriters.emit p (Machine.x86.store 4 (w % 2^32)).data.toList ++ post ∧
    Separate p (post ++ o.jobs.one.notes ++ o.jobs.four ++ o.jobs.five)

theorem Scalar.patch {o : Output r prep a d} {p src dst : Nat}
    (h : Scalar o p src dst) : Patch o p (delta src dst) := by
  obtain ⟨pre,post,w,hw,stores,safe⟩ := h
  have value : w % 2^32 = CoreLink.Patch.word 4 (delta src dst) := by
    change w % 4294967296 = (delta src dst % 4294967296).toNat
    unfold delta
    omega
  rw [value] at stores
  exact ⟨pre,post,stores,safe⟩

theorem written (o : Output r prep a d) {p : Nat} {v : Int}
    (patch : Patch o p v) (fit : -2^31 ≤ v ∧ v < 2^31) :
    Relr.Elf.number o.jobs.image p 4 = CoreLink.Patch.word 4 v := by
  obtain ⟨pre,post,inputs,safe⟩ := patch
  have hit : (p+3,(encoded v).data[3]!) ∈ o.jobs.one.inputs := by
    rw [inputs]
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have room : p+4 ≤ (write (zeros o.jobs.size) pre).size := by
    rw [DriverOpenStatic.write_size]
    change p+4 ≤ (Array.replicate o.jobs.size (0 : UInt8)).size
    rw [Array.size_replicate]
    exact o.bounded _ List.mem_cons_self _ hit
  have read := readWord room fit safe
  simp only [Writers.image,o.staticImage,o.noFrames,inputs,write_append] at read ⊢
  exact read

#print axioms readWord
#print axioms Scalar.patch
#print axioms written
end LinkReference.Equivalence.DriverImageEdges
