import LinkPic
import LinkDeltaImage
import LinkDeltaHistory

/-! Sparse updates use the final PIC fields, including the chosen
instruction edits, shared GOT, both relocation tables and startup.
An old file supplies bytes only. Its layout is never consulted. -/
namespace LinkReference.Pic.Repair
open LinkDelta LinkLayout LinkObjects Relr.Elf

def pending (old : ByteArray) (p : Plan) : Option Patch := do
  guard (p.dir.Protected p.fields ∧ Allowed p.dir.size p.fields)
  guard (Cell.ready p.dir.size 0 p.dir.cells)
  return patch old p.dir.size (writesFor p.dir p.fields)

theorem pending_exact (old : ByteArray) (p : Plan) :
    ((pending old p).bind fun q => q.run old) = p.write := by
  by_cases h : p.dir.Protected p.fields ∧ Allowed p.dir.size p.fields
  · by_cases ready : Cell.ready p.dir.size 0 p.dir.cells
    · obtain ⟨apart,fits⟩ := safe h.1 ((Cell.ready_iff ..).mp ready) h.2
      have same := patch_exact old apart fits
      rw [writesFor,batch_append] at same
      simpa [pending,Plan.write,Cell.pack,guard,h,ready,writesFor] using same
    · simp [pending,Plan.write,Cell.pack,guard,h,ready,failure]
  · simp [pending,Plan.write,guard,h,failure]

abbrev Edit := Options × Request

def fresh (e : Edit) := Pic.link e.1 e.2

def repair : LinkDelta.Repair Unit Edit := fun s e => do
  let x ← Pic.prepare e.1 e.2
  finish s (pending s.input x.plan) () "unrepresentable PIC layout or relocation" fun b =>
    need (x.verified b) "inconsistent static PIE relocation table"

/-- Equality includes rejected inputs and failed range retries. -/
theorem equivalent : Equivalent repair fresh := by
  intro s e
  unfold repair fresh Pic.link
  cases Pic.prepare e.1 e.2 with
  | error => rfl
  | ok x => exact finish_exact s _ _ _ _ x.plan.write (pending_exact ..)

variable {s : State Unit} {e : Edit} {u : Update s}

theorem installed (ok : repair s e = .ok u) :
    Pic.link e.1 e.2 = .ok u.file ∧ Pic.check e.1 e.2 u.file ∧
    u.patch.run s.input = some u.file := by
  have freshOk : Pic.link e.1 e.2 = .ok u.file := by
    change fresh e = .ok u.file
    rw [← equivalent s e,ok]
    rfl
  exact ⟨freshOk,Pic.link_correct freshOk,u.wrote⟩

/-- Resizing alone can remove a stale tail. All surviving bytes,
including padding, determine whether an actual store is needed. -/
theorem no_stores (ok : repair s e = .ok u) :
    u.patch.writes = [] ↔ u.file = resize s.input u.patch.size := by
  obtain ⟨x,_,rest⟩ := bind_read ok
  have found := (finish_cache rest).2
  by_cases h : x.plan.dir.Protected x.plan.fields ∧ Allowed x.plan.dir.size x.plan.fields
  · by_cases ready : Cell.ready x.plan.dir.size 0 x.plan.dir.cells
    · obtain ⟨apart,fits⟩ := safe h.1 ((Cell.ready_iff ..).mp ready) h.2
      have eq : patch s.input x.plan.dir.size (writesFor x.plan.dir x.plan.fields) = u.patch := by
        simpa [pending,guard,h,ready] using found
      have wrote := u.wrote
      rw [← eq,patch_exact _ apart fits] at wrote
      rw [← eq,patch_null _ apart fits,wrote,Option.some.injEq]
      rfl
    · simp [pending,guard,h,ready,failure] at found
  · simp [pending,guard,h,failure] at found

theorem edits (s : State Unit) (es : List Edit) :
    (run repair s es).1 = es.map fresh ∧
    (run repair s es).2.file = (es.map fresh).foldl visible s.file :=
  history equivalent s es

end LinkReference.Pic.Repair
