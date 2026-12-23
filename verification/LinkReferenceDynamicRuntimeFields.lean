import LinkReferenceDynamicRuntimeMapping

/-! Fields of an x86-64 file that name an address or an import: PC-relative words, GOT words and PLT jumps. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (File read)
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open Relr.Dynamic.PltX86 (rip fits disp)
open TlsCompare (initial)

def dest (o : Image) (p : Nat) := rip (p+4) (peek 4 (initial o) p)

/-- Instructions can have an immediate after disp32. Frame records
use the field address for pcrel and the header base for datarel. -/
def Relative (m : File) (field base target : Nat) :=
  fits target base ∧ peek 4 m field = disp target base

instance (m p q v) : Decidable (Relative m p q v) := by unfold Relative fits; infer_instance

def Target (o : Image) (p v : Nat) :=
  Relative (initial o) p (p+4) v

instance (o p v) : Decidable (Target o p v) := by unfold Target; infer_instance

def Imported (o : Image) (i : Nat) (a : Import) :=
  0 < i ∧ a.provider ∈ o.dir.needed ∧ o.raw[i]? = some ⟨a.name,0x10+a.kind,0,0,0⟩ ∧
  o.ver.entries[i]? = some (a.version.map fun v => ⟨v,false,some a.provider⟩)

instance (o i a) : Decidable (Imported o i a) := by unfold Imported; infer_instance

def cell (o : Image) (p : Nat) (indirect : Bool) :=
  let q := dest o p
  if indirect then q else dest o (TlsCompare.opcode (initial o) q+2)

def Branch (o : Image) (rs : List Record) (p : Nat) (indirect : Bool) (slot i : Nat) :=
  Code o rs p 4 ∧
  if indirect then
    Target o p slot ∧ Record.mk slot 6 i 0 false ∈ rs
  else
    let q := dest o p
    let jump := TlsCompare.opcode (initial o) q
    Target o p q ∧ Code o rs q (jump+6-q) ∧ peek 2 (initial o) jump = 0x25ff ∧
    Target o (jump+2) slot ∧ (Record.mk slot 7 i 0 true ∈ rs ∨ Record.mk slot 6 i 0 false ∈ rs)

instance (o rs p indirect slot i) : Decidable (Branch o rs p indirect slot i) := by
  unfold Branch
  infer_instance

def Interpreter (o : Image) (loader : Name) :=
  ∃ h ∈ o.dir.ss, o.dir.ss.filter (·.kind == 3) = [h] ∧
    h.filesz = loader.length+1 ∧ h.offset+h.filesz ≤ o.src.bytes.size ∧
    read (bytes o.src.bytes) h.offset h.filesz = loader ++ [0]

instance (o loader) : Decidable (Interpreter o loader) := by unfold Interpreter; infer_instance

end LinkReference.Dynamic.RuntimeCompare
