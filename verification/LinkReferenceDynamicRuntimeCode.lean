import LinkReferenceDynamicRuntimeFixed

/-! Compare the loaded bytes of an input function at its two placements.
Only originally relocated operands and the precise TLS instruction
sequences can change. Keep the other bytes, including branches within
the function, opcodes, constants and landing pads. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (File)
open TlsCompare (initial)

def Subject.movable (x : Subject) :=
  let j := x.job
  let fixed := j.fixups.fixed
  let directs := j.direct.filter (·.source == ".text")
  let positions := directs.map (·.offset) ++ j.calls.map (·.offset) ++
    j.fixups.indirect.map (·.offset) ++ fixed.map (·.offset)
  positions.map (fun p => (p,p+4)) ++ (fixedCode x).map extent ++
    x.tls.map (fun u => (u.start,u.stop)) ++ x.imports.map (fun u => (u.start,u.stop))

def Content (x : Subject) (p : Position) (mem : File) (movable : List (Nat × Nat)) :=
  let f := p.label
  ∃ text ∈ (x.job.pieces.find? (·.label == ".text")).toList,
    f.offset+f.size ≤ text.content.length ∧
    ∀ i ∈ List.range f.size, text.content[f.offset+i]? = some (mem (p.address+i)) ∨
      ∃ q ∈ movable, f.offset ≤ q.1 ∧ q.2 ≤ f.offset+f.size ∧ q.1 ≤ f.offset+i ∧ f.offset+i < q.2

instance (x p mem movable) : Decidable (Content x p mem movable) := by
  unfold Content
  infer_instance

def Body (x : Subject) (p : Position) (mem : File) := Content x p mem x.movable

instance (x p mem) : Decidable (Body x p mem) := by unfold Body; infer_instance

def Caller {x : Subject} {b : ByteArray} (s : Scan x b) (ref : Bool) (p : Position) :=
  p.Valid x s.obj s.rows ref ∧ Body x p (initial s.obj) ∧
  ∀ r ∈ fixedCode x, covers p.label (extent r).1 ((extent r).2-(extent r).1) = true →
    Fixed x s.obj s.rows ref p r

instance {x : Subject} {b : ByteArray} (s : Scan x b) (ref p) : Decidable (Caller s ref p) := by
  unfold Caller
  infer_instance

end LinkReference.Dynamic.RuntimeCompare
