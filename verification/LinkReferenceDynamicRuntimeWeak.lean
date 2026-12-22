import LinkReferenceDynamicRuntimeRanges

/-! An archive may leave a weak reference unresolved. The caller can
test the GOT word before calling through a separate PLT entry. Require
the original weak binding and version on both paths. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Store (read)
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open Relr.Dynamic.PltX86 (rip)
open TlsCompare (initial)

def Optional (o : Image) (i : Nat) (a : Import) :=
  -- On an undefined unversioned weak reference glibc uses the
  -- unversioned lookup for both VER_NDX_LOCAL and VER_NDX_GLOBAL.
  0 < i ∧ (i ∈ o.ver.locals → a.provider = [] ∧ a.version = none) ∧
  o.raw[i]? = some ⟨a.name,0x20+a.kind,0,0,0⟩ ∧
  (a.provider = [] → a.version = none) ∧
  (a.provider = [] ∨ a.provider ∈ o.dir.needed) ∧
  o.ver.entries[i]? = some (a.version.map fun v => ⟨v,false,some a.provider⟩)

instance (o i a) : Decidable (Optional o i a) := by unfold Optional; infer_instance

def Requested (x : Subject) (o : Image) (i : Nat) (a : Import) :=
  if a ∈ x.job.weakImports then (a.kind = 0 ∨ a.kind = 2) ∧ Optional o i a
  else i ∉ o.ver.locals ∧ a.kind = 2 ∧ Imported o i a

instance (x o i a) : Decidable (Requested x o i a) := by unfold Requested; infer_instance

def weakSites (x : Subject) :=
  x.job.fixups.indirect.filter fun a => !a.operand.branch &&
    (x.job.imports[a.sym-1]?).any fun i => x.job.weakImports.contains i

def guardedSlot (o : Image) (q : Nat) (r : Access) :=
  rip (q+r.operand.width) (peek 4 (initial o) q)

def Guard (x : Subject) (o : Image) (rs : List Record) (p : Position) (r : Access) :=
  let q := p.pc r.offset
  let op := r.operand
  let slot := guardedSlot o q r
  let i := (o.raw.findIdx fun d => (x.job.imports[r.sym-1]?).any fun a => d.name == a.name)
  let n := op.opcode.length
  0 < r.sym ∧ n ≤ q ∧ Code o rs (q-n) (n+op.width) ∧
    read (initial o) (q-n) n = op.opcode ∧ read (initial o) (q+4) op.trailing.length = op.trailing ∧
    Relative (initial o) q (q+op.width) slot ∧
    ∃ a ∈ x.job.imports[r.sym-1]?, a ∈ x.job.weakImports ∧ Optional o i a ∧
      Record.mk slot 6 i 0 false ∈ rs

instance (x o rs p r) : Decidable (Guard x o rs p r) := by unfold Guard; infer_instance

end LinkReference.Dynamic.RuntimeCompare.Unwind
