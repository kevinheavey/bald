import LinkReferenceDynamicRuntimeCrt
import LinkStartupAudit

/-! Follow the complete direct routines from the loader's dynamic tags.
Gaps between calls must be entire NOPs. The system CRT is identified by
the guarded profiling hook, independently of any application calls. -/
namespace LinkReference.Dynamic.RuntimeCompare.Crt
open TlsCompare (initial)
open LinkObjects.StartupAudit (decode nops)
open Relr.Store (read)

/-- The optional __gmon_start__ branch and guard from crti.o. -/
def system (s : View) :=
  (s.obj.dir.ts.lookup 12).any fun p =>
    let q := skip s p
    bytesAt s (q+4) [0x48,0x8b,5] && hook s "__gmon_start__" (dest s.obj (q+7)) &&
      bytesAt s (q+11) [0x48,0x85,0xc0,0x74,2,0xff,0xd0]

def first (s : View) (tag p : Nat) :=
  skip s p + (if tag == 12 && system s then 18 else 4)

structure Trace where
  fields : List Nat
  stop : Nat

/-- Recover the positions of the E8 displacements before looking up
any callee. The validity check below rechecks the complete partition. -/
def trace (s : View) (tag : Nat) : Trace := Id.run do
  let some p := s.obj.dir.ts.lookup tag | return ⟨[],0⟩
  let mut q := first s tag p
  let mut fields := []
  for _ in [:s.obj.src.bytes.size] do
    if initial s.obj q == 0xe8 then
      fields := (q+1) :: fields
      q := q+5
    else
      let some nop := nops.find? (bytesAt s q) | break
      q := q+nop.length
  return ⟨fields.reverse,q⟩

def gaps (start : Nat) (a : Trace) :=
  (start :: a.fields.map (·+4)).zip (a.fields.map (·-1) ++ [a.stop])

def Gap (s : View) (p q : Nat) :=
  p ≤ q ∧ q-p < page ∧ decode (q-p) (read (initial s.obj) p (q-p)) = true

def Body (s : View) (tag p : Nat) (a : Trace) :=
  let q := skip s p
  let start := first s tag p
  0 < p ∧ start ≤ a.stop ∧
  (system s = false → q = p+4 ∧ a.fields ≠ []) ∧
  (a.fields = [] → a.stop = start) ∧
  Code s.obj s.rows p (a.stop+5-p) ∧
  bytesAt s q [0x48,0x83,0xec,8] = true ∧ bytesAt s a.stop Batch.epilogue = true ∧
  (∀ g ∈ gaps start a, Gap s g.1 g.2) ∧
  ∀ f ∈ a.fields, start < f ∧ f+4 ≤ a.stop ∧ initial s.obj (f-1) = 0xe8

def Checked (s : View) (tag : Nat) :=
  match s.obj.dir.ts.lookup tag with
  | none => system s = false ∧ (trace s tag).fields = []
  | some p => Body s tag p (trace s tag)

instance (s tag) : Decidable (Checked s tag) := by
  unfold Checked Body Gap
  split <;> infer_instance

end LinkReference.Dynamic.RuntimeCompare.Crt
