import LinkReferenceDynamicRuntimeCatalog
import LinkReferenceDynamicCompareUnwind

/-! A toolchain can add frames for its process entry and the two
standard x86-64 PLT sequences. Classify by the physical code and
relocations, keeping unrelated extra functions out of the comparison. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open Relr.Dynamic.PltX86 (pushed)
open Relr.Store (read)
open TlsCompare (initial)

def jumps (rs : List Record) := rs.filter fun r => r.plt && r.kind == 7

def Plt (f : Frame) (o : Image) (rs : List Record) :=
  let m := initial o
  let p := f.row.span.start
  let js := jumps rs
  p%16 = 0 ∧ f.row.span.size = 16*(js.length+1) ∧
  Frames.Cfa.program Compare.Unwind.pltRules = some f.ops ∧
  (∃ g ∈ o.dir.ts.lookup 3, peek 2 m p = 0x35ff ∧ Target o (p+2) (g+8) ∧
    peek 2 m (p+6) = 0x25ff ∧ Target o (p+8) (g+16) ∧
    (read m (p+12) 4 = [15,31,64,0] ∨ read m (p+12) 4 = [144,144,144,144])) ∧
  ∀ e ∈ js.indexed, let q := p+16*(e.1+1)
    peek 2 m q = 0x25ff ∧ Target o (q+2) e.2.offset ∧
    pushed (q+6) (read m (q+6) 10) = some (e.1,p)

instance (f o rs) : Decidable (Plt f o rs) := by unfold Plt; infer_instance

def Got (f : Frame) (o : Image) (rs : List Record) :=
  let m := initial o
  let p := f.row.span.start
  f.ops = [] ∧ p%8 = 0 ∧ f.row.span.size%8 = 0 ∧
  ∀ i ∈ List.range (f.row.span.size/8), let q := p+8*i
    peek 2 m q = 0x25ff ∧ peek 2 m (q+6) = 0x9066 ∧
      ∃ r ∈ rs, r.kind = 6 ∧ Target o (q+2) r.offset

instance (f o rs) : Decidable (Got f o rs) := by unfold Got; infer_instance

variable {x : Subject} {b : ByteArray}

def Generated (s : Scan x b) (f : Frame) :=
  let o := s.obj
  let p := number b 24 8
  let endbr := if peek 4 (initial o) p == 0xfa1e0ff3 then 4 else 0
  let entry := x.job.startup.isSome = true ∧ f.row.span.start = p ∧
    f.row.span.size = endbr+Libc.mainPC+7 ∧ peek 2 (initial o) (p+endbr+Libc.mainPC) = 0x15ff
  match f.kind with
  | .startup => entry ∧ f.ops = []
  -- Some glibc entry stubs mark the return address undefined just
  -- after ENDBR64 in the FDE, sharing a regular CIE with user code.
  | .regular => Plt f o s.rows ∨ Got f o s.rows ∨
      (entry ∧ endbr = 4 ∧ f.ops = [Frames.Cfa.Op.advance 4, Frames.Cfa.Op.save 16 .undefined])
  | .handler .. => False

instance (s : Scan x b) (f) : Decidable (Generated s f) := by
  unfold Generated
  split <;> infer_instance

end LinkReference.Dynamic.RuntimeCompare.Unwind
