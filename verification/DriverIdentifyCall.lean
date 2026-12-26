import DriverFinish

/-! The output effect of write_build_id for missing metadata and verbatim IDs.
The layout supplies an offset to Rust. Calls.identify only gets settings and
bytes, so recover that offset from the image and prove it agrees on Prepared
inputs. Nothing requires reading an image when the filter drops the note. -/
namespace DriverIdentifyCall
open DriverFinish LinkReference.Equivalence

/-- The part of layout.metadata.build_id used at the call site, including
the output section's is_nobits result. The payload is BuildId::verbatim. -/
structure Fixed where
  nobits : Bool
  note : Note

def request (info : Option Fixed) : Option Note :=
  (info.filter fun f => !f.nobits).map Fixed.note

/-- Model the checked mutable slice in the Some(bytes) arm. The recorded
cache length does not truncate this copy. whole only borrows the result. -/
def write_build_id (b : ByteArray) : Option (Nat × ByteArray) → Option ByteArray
  | none => some b
  | some (p,bytes) =>
    if p + bytes.size ≤ b.size then
      some (b.extract 0 p ++ bytes ++ b.extract (p + bytes.size) b.size)
    else none

def writer (info : Option Fixed) (b : ByteArray) : Option ByteArray :=
  write_build_id b ((request info).map fun n => (n.offset + n.ownStart + 16,n.payload))

theorem writer_eq (info : Option Fixed) (b : ByteArray) :
    writer info b = identify (request info) b := by
  unfold writer
  cases request info with
  | none => rfl
  | some n =>
    change write_build_id b (some (n.descriptor,n.payload)) = _
    simp only [write_build_id,identify,CoreLink.Patch.put]
    split
    · rw [ByteArray.copySlice_eq_append]
      have len : min n.payload.size (n.payload.data.size - 0) = n.payload.size := by
        change min n.payload.size (n.payload.size - 0) = _
        simp
      rw [len,Nat.zero_add,ByteArray.extract_zero_size]
      rfl
    · rfl

/-- Implementation at the type of Calls.identify. A mismatched descriptor
width or a missing identity cannot silently suppress a requested write. -/
def call (payload : Option ByteArray) (b : ByteArray) : Option ByteArray :=
  match payload with
  | none => some b
  | some bytes => do
    let x ← (LinkFinish.Image.read b).toOption
    let (p,width) ← x.identity
    guard (width = bytes.size)
    write_build_id b (some (p,bytes))

theorem agrees {info : Option Fixed} {b : ByteArray}
    (prepared : Prepared b (request info)) :
    call ((request info).map Note.payload) b = writer info b := by
  unfold writer
  cases h : request info with
  | none => rfl
  | some n =>
    rw [h] at prepared
    obtain ⟨x,k,r,d⟩ := prepared
    simp only [Option.map_some,call,d.read,Except.toOption,Option.bind_eq_bind,
      Option.bind_some,d.located.1]
    rfl

variable {i : Between} (c : LinkRoutes.Calls i.types)
  (m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses))

/-- Install just the last call. The settings projection gives the surviving
fixed bytes, without any position, image or finished output. -/
def install (payload : i.Settings → Option ByteArray) : LinkRoutes.Calls i.types :=
  { c with identify := fun s => call (payload s) }

/-- Only the payload needs to agree with settings. In particular, layouts
of two reachable writes with identical settings can use different offsets. -/
theorem inputs (payload : i.Settings → Option ByteArray)
    (metadata : i.Settings → (i.Sections × i.Addresses) → Option Fixed)
    (source : ∀ files args p extra kept x t l b, Ready (driven (install c payload)) m files args p extra kept x t l →
      (driven (install c payload)).write x t l = some b →
      payload x.settings = (request (metadata x.settings l)).map Note.payload ∧
      Prepared b (request (metadata x.settings l))) :
    FinishInputs (fun s l _ => request (metadata s l)) (install c payload) m := by
  intro files args p extra kept x t l b ready written
  obtain ⟨bytes,prepared⟩ := source files args p extra kept x t l b ready written
  refine ⟨?_,prepared⟩
  change call (payload x.settings) b = _
  rw [bytes]
  exact (agrees prepared).trans (writer_eq _ _)

/-- No layout or readability premise for the disabled driver. -/
theorem disabled :
    FinishInputs (fun _ _ _ => none) (install c (fun _ => none)) m := by
  intro _ _ _ _ _ _ _ _ _ _ _
  exact ⟨rfl,True.intro⟩

/-- Explicit Hex on a file-backed section. Only Prepared remains, for
the note at the writer's location with those exact bytes. -/
theorem fixed (bytes : i.Settings → ByteArray)
    (atNote : i.Settings → (i.Sections × i.Addresses) → Nat × Nat)
    (prepared : ∀ files args p extra kept x t l b, Ready (driven (install c (fun s => some (bytes s)))) m files args p extra kept x t l →
      (driven (install c (fun s => some (bytes s)))).write x t l = some b →
      Prepared b (some ⟨(atNote x.settings l).1,(atNote x.settings l).2,bytes x.settings⟩)) :
    ∀ files args p extra kept x t l b,
      Ready (driven (install c (fun s => some (bytes s)))) m files args p extra kept x t l →
      (driven (install c (fun s => some (bytes s)))).write x t l = some b →
      ∃ out, (driven (install c (fun s => some (bytes s)))).finish x l b = some out ∧
        LinkFinish.Extends b out := by
  apply driver_finish
    (inputs c m (fun s => some (bytes s))
      (fun s l => some ⟨false,⟨(atNote s l).1,(atNote s l).2,bytes s⟩⟩) ?_)
  intro files args p extra kept x t l b ready written
  exact ⟨rfl,prepared files args p extra kept x t l b ready written⟩

#print axioms fixed
#print axioms writer_eq
#print axioms agrees
#print axioms inputs
#print axioms disabled
end DriverIdentifyCall
