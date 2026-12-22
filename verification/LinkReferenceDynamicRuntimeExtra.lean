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

def Plt (f : Frame) (o : Image) (rs : List Record) :=
  let m := initial o
  let p := f.row.span.start
  let js := Ibt.jumps rs
  let n := 16*(js.length+1)
  p%16 = 0 ∧
  (match o.dir.ts.lookup TlsStub.plt with
    | none => f.row.span.size = n
    | some stub => stub = p+n ∧ f.row.span.size = n+16) ∧
  Frames.Cfa.program Compare.Unwind.pltRules = some f.ops ∧
  (∃ g ∈ o.dir.ts.lookup 3, peek 2 m p = 0x35ff ∧ Target o (p+2) (g+8) ∧
    peek 2 m (p+6) = 0x25ff ∧ Target o (p+8) (g+16) ∧
    (read m (p+12) 4 = [15,31,64,0] ∨ read m (p+12) 4 = [144,144,144,144])) ∧
  ∀ e ∈ js.indexed, let q := p+16*(e.1+1)
    peek 2 m q = 0x25ff ∧ Target o (q+2) e.2.offset ∧
    pushed (q+6) (read m (q+6) 10) = some (e.1,p)

instance (f o rs) : Decidable (Plt f o rs) := by
  unfold Plt
  dsimp only
  split <;> infer_instance

def Got (f : Frame) (o : Image) (rs : List Record) :=
  let m := initial o
  let p := f.row.span.start
  f.ops = [] ∧ p%8 = 0 ∧ f.row.span.size%8 = 0 ∧
  ∀ i ∈ List.range (f.row.span.size/8), let q := p+8*i
    peek 2 m q = 0x25ff ∧ peek 2 m (q+6) = 0x9066 ∧
      ∃ r ∈ rs, r.kind = 6 ∧ Target o (q+2) r.offset

instance (f o rs) : Decidable (Got f o rs) := by unfold Got; infer_instance

/-- In a split PLT, the first entry is the usual PLT0. The other
entries start with ENDBR64, so their push finishes at byte nine.
The separately indexed bound entries never change the stack. -/
def Split (f : Frame) (o : Image) (rs : List Record) :=
  let p := f.row.span.start
  let n := 16*((Ibt.jumps rs).length+1)
  (match o.dir.ts.lookup TlsStub.plt with
    | none => f.row.span.size = n
    | some stub => stub = p+n ∧ f.row.span.size = n+16) ∧
  Frames.Cfa.program (Compare.Unwind.pltRulesFor true) = some f.ops ∧ Ibt.Cold o rs p

instance (f o rs) : Decidable (Split f o rs) := by
  unfold Split
  dsimp only
  split <;> infer_instance

def EntryAt (o : Image) (q dst : Nat) :=
  let m := initial o
  peek 4 m q = 0xfa1e0ff3 ∧ peek 2 m (q+4) = 0x25ff ∧
  Target o (q+6) dst ∧ read m (q+10) 6 = [102,15,31,68,0,0]

def BoundEntries (f : Frame) (o : Image) (rs : List Record) :=
  let p := f.row.span.start
  let js := Ibt.jumps rs
  f.ops = [] ∧ p%16 = 0 ∧ f.row.span.size%16 = 0 ∧
    ((f.row.span.size = 16*js.length ∧
      ∀ e ∈ js.indexed, EntryAt o (p+16*e.1) e.2.offset) ∨
     ∀ i ∈ List.range (f.row.span.size/16), ∃ r ∈ rs,
       r.kind = 6 ∧ EntryAt o (p+16*i) r.offset)

instance (f o rs) : Decidable (BoundEntries f o rs) := by
  unfold BoundEntries EntryAt
  infer_instance

variable {x : Subject} {b : ByteArray}

def helpers (x : Subject) : List GcHelpers.Helper :=
  match x.input with
  | .executable e => e.helpers
  | .mixed .. => []

/-- This helper has no live counterpart. Its entire body must match the
discarded input, and the symbol must still be hidden, weak and unique.
An exported implementation could affect dynamic symbol resolution. -/
def Retained (s : Scan x b) (f : Frame) (h : GcHelpers.Helper) :=
  let a := f.row.span
  f.kind = .regular ∧ Cxx.resume.provider ∈ s.obj.dir.needed ∧
  (s.obj.raw.all (·.name != h.name)) = true ∧
  ((s.syms.filter fun y => y.name == h.name && y.info == 0x22 && y.other == 2 &&
    0 < y.sect && y.sect < 0xff00 && y.size == a.size).map (·.value)) = [a.start] ∧
  a.size = h.text.length ∧ read (initial s.obj) a.start a.size = h.text ∧
  Frames.Cfa.program h.instructions = some f.ops

instance (s : Scan x b) (f h) : Decidable (Retained s f h) := by
  unfold Retained
  infer_instance

def Generated (s : Scan x b) (f : Frame) :=
  let o := s.obj
  let p := number b 24 8
  let endbr := if peek 4 (initial o) p == 0xfa1e0ff3 then 4 else 0
  let entry := x.job.startup.isSome = true ∧ f.row.span.start = p ∧
    f.row.span.size = endbr+Libc.mainPC+7 ∧ peek 2 (initial o) (p+endbr+Libc.mainPC) = 0x15ff
  match f.kind with
  | .startup => entry ∧ f.ops = []
  | .regular =>
    if x.job.ibt then Split f o s.rows ∨ BoundEntries f o s.rows
    else
      -- Some glibc entry stubs mark the return address undefined just
      -- after ENDBR64 in the FDE, sharing a regular CIE with user code.
      Plt f o s.rows ∨ Got f o s.rows ∨
        (entry ∧ endbr = 4 ∧ f.ops = [Frames.Cfa.Op.advance 4, Frames.Cfa.Op.save 16 .undefined])
  | .handler .. => False

instance (s : Scan x b) (f) : Decidable (Generated s f) := by
  unfold Generated
  split <;> infer_instance

end LinkReference.Dynamic.RuntimeCompare.Unwind
