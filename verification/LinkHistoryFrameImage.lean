import LinkHistoryFrameTables
import LinkReferenceArchLoad

/-! A text-only cross link can retain every instruction at its
entry-relative address while moving, appending and retiring frame
records. The two unwind streams need not be byte-identical. -/
namespace LinkHistoryFrames
open LinkObjects LinkObjects.Unwind LinkReference LinkPlan Relr.Elf Relr.Mapping

def entry (b : ByteArray) := number b 24 8

def tableAt (l : Layout) (p : Part) : Table :=
  let x := atId l p.block.id
  ⟨x.address,x.file,p.size⟩

def place (j : Job) (id : Nat) (file fresh : ByteArray) (t : Table) :
    ResultOf Layout := do
  let bases ← j.parts.mapM fun p => do
    let i := p.block.id
    if i == id then return Base.mk i t.address t.offset
    let a := (atId (layout j) i).address + entry file - entry fresh
    if p.size == 0 then return Base.mk i a 0
    let some off := mapRange (segments file) file.size a p.size
      | throw "unmapped incremental code"
    return Base.mk i a off
  return bases ++ j.absoluteBases

def SameText (j : Job) (l : Layout) (file fresh : ByteArray) (p : Part) : Prop :=
  let x := (atId l p.block.id).address
  let y := (atId (layout j) p.block.id).address
  p.zeroFill = false ∧ (p.size = 0 ∨ partPermissions p = 5) ∧
    x + entry fresh = y + entry file ∧ memory file x p.size = memory fresh y p.size

instance (j l file fresh p) : Decidable (SameText j l file fresh p) := by
  unfold SameText
  infer_instance

/-- Each live record describes an entire function section. -/
def Covers (j : Job) (l : Layout) (id : Nat) (e : Entry) :=
  ∃ p ∈ j.parts, p.block.id ≠ id ∧ (atId l p.block.id).address = e.row.span.start ∧
    p.size = e.row.span.size

instance (j l id e) : Decidable (Covers j l id e) := by unfold Covers; infer_instance

structure Snapshot where
  fresh : ByteArray
  job : Job
  frame : Part
  bases : Layout
  native : Directory
  records : List Entry

def compare (p : Arch.InputPlan) (file : ByteArray) : ResultOf Snapshot := do
  let fresh ← p.link
  let j ← p.finish
  let [q] := j.parts.filter (·.name == LinkReserved.ascii ".eh_frame")
    | throw "expected one reference frame part"
  let id := q.block.id
  let d ← directory p.arch.machine file
  let rs ← scan p.arch.machine fresh (tableAt (layout j) q) false
  let l ← place j id file fresh d.table
  need (decide (Mapping j l file p.arch.machine ∧ number file 48 4 = p.arch.flags ∧
    entry file % p.arch.ialign = 0 ∧ q.size ≤ d.table.size)) "invalid incremental mapping"
  need (decide (∀ x ∈ j.parts, x.block.id ≠ id → SameText j l file fresh x))
    "different loaded text"
  need (decide (∀ e ∈ d.entries, Covers j l id e)) "frame misses native function"
  need (decide (∀ e ∈ rs, Covers j (layout j) id e)) "frame misses reference function"
  need (decide ((d.entries.map (view (entry fresh))).Perm (rs.map (view (entry file)))))
    "different live unwind program"
  return ⟨fresh,j,q,l,d,rs⟩

end LinkHistoryFrames
