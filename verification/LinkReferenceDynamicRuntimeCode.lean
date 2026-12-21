import LinkReferenceDynamicRuntimeEntry

/-! Compare the loaded bytes of an input function at its two placements.
Only originally relocated operands and the precise TLS instruction
sequences can change. Keep the other bytes, including branches within
the function, opcodes, constants and landing pads. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (File)
open TlsCompare (initial)

def Subject.fields : Subject → List LinkLayout.Field
  | .executable x => x.fields
  | .mixed x _ => x.fields

def Subject.movable (x : Subject) :=
  let base := x.text
  let regular := x.fields.filterMap fun f =>
    if base ≤ f.file then some (f.file-base,f.file-base+f.width) else none
  regular ++ x.job.calls.map (fun r => (r.offset,r.offset+4)) ++
    x.tls.map (fun u => (u.start,u.stop)) ++ x.imports.map (fun u => (u.start,u.stop))

def Body (x : Subject) (p : Position) (mem : File) :=
  let movable := x.movable
  let f := p.label
  ∃ text ∈ (x.job.pieces.find? (·.label == ".text")).toList,
    f.offset+f.size ≤ text.content.length ∧
    ∀ i ∈ List.range f.size, text.content[f.offset+i]? = some (mem (p.address+i)) ∨
      ∃ q ∈ movable, f.offset ≤ q.1 ∧ q.2 ≤ f.offset+f.size ∧ q.1 ≤ f.offset+i ∧ f.offset+i < q.2

instance (x p mem) : Decidable (Body x p mem) := by
  unfold Body
  infer_instance

def Caller {x : Subject} {b : ByteArray} (s : Scan x b) (ref : Bool) (p : Position) :=
  p.Valid x s.obj s.rows ref ∧ Body x p (initial s.obj)

instance {x : Subject} {b : ByteArray} (s : Scan x b) (ref p) : Decidable (Caller s ref p) := by
  unfold Caller
  infer_instance

end LinkReference.Dynamic.RuntimeCompare
