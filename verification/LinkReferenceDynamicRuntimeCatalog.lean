import LinkReferenceDynamicRuntimeFrames

/-! Keep witnesses for both the PC-ordered search and all physical
records. Certify the bytes of the complete header and frame stream
against the actual load map and relocation widths. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open LinkObjects.Unwind (Before)
open TlsCompare (initial)

def Header (d : Directory) (o : Image) (rs : List Record) :=
  let h := d.address
  let m := initial o
  Mapped o rs h (12+8*d.rows.length) ∧ peek 4 m h = 0x3b031b01 ∧
  Relative m (h+4) (h+4) d.frame ∧ peek 4 m (h+8) = d.rows.length ∧
  d.rows.Pairwise Before ∧ ∀ e ∈ d.rows.indexed,
    Relative m (h+12+8*e.1) h e.2.span.start ∧ Relative m (h+16+8*e.1) h e.2.fde

instance (d o rs) : Decidable (Header d o rs) := by unfold Header; infer_instance

def Inside (d : Directory) (stop : Nat) (f : Frame) :=
  d.frame ≤ f.cie ∧ f.row.fde+f.size ≤ stop ∧ f.row ∈ d.rows

instance (d stop f) : Decidable (Inside d stop f) := by unfold Inside; infer_instance

def Entire (d : Directory) (o : Image) (rs : List Record) (fs : List Frame) (stop : Nat) :=
  Mapped o rs d.frame (stop-d.frame) ∧
  (d.address+12+8*d.rows.length ≤ d.frame ∨ stop ≤ d.address) ∧
  (fs.map (·.row)) = d.rows.mergeSort (·.fde ≤ ·.fde) ∧
  d.rows ≠ [] ∧ (∀ f ∈ fs, Inside d stop f ∧ f.valid o rs)

instance (d o rs fs stop) : Decidable (Entire d o rs fs stop) := by
  unfold Entire
  infer_instance

variable {x : Subject} {b : ByteArray}

structure Catalog (s : Scan x b) where
  index : Directory
  frames : List Frame
  stop : Nat
  found : directory s.obj = .ok index
  stream : walk s.obj index = .ok (frames,stop)
  header : Header index s.obj s.rows
  entire : Entire index s.obj s.rows frames stop

def inspect (s : Scan x b) : Except String (Catalog s) := do
  let ⟨d,h⟩ ← Extended.witness (directory s.obj)
  let ⟨(fs,stop),stream⟩ ← Extended.witness (walk s.obj d)
  let ⟨header⟩ ← Extended.require (Header d s.obj s.rows) "invalid loaded frame header"
  let ⟨all⟩ ← Extended.require (Entire d s.obj s.rows fs stop) "invalid frame or CFA program"
  return ⟨d,fs,stop,h,stream,header,all⟩

end LinkReference.Dynamic.RuntimeCompare.Unwind
