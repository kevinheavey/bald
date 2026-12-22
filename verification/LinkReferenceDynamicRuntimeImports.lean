import LinkReferenceDynamicRuntimeProviders

/-! Follow PIE calls through the original resolver or a length-preserving
GD/descriptor to IE relaxation. Account for every physical TLS request,
including shared slots, descriptors and separated halves of a GD pair. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Dynamic.Runtime (Record)
open TlsUse (Use)

structure ImportSite where
  caller : Position
  access : TlsCompare.Access

variable {x : Subject} {b : ByteArray} {v : Template} {ref : Bool} {s : Scan x b}

/-- Every decoded prefix, suffix and displacement lies in the same
sized caller. A relaxed GD instruction uses the original call operand. -/
def Footprint (f : RuntimeLabel) (u : Use) :=
  covers f u.start (u.stop-u.start) = true ∧
  u.start+u.before.length = u.field ∧ u.field+4+u.after.length ≤ u.stop ∧
  (if u.slot.model = .gd then 4 else 3) ≤ u.field

instance (f u) : Decidable (Footprint f u) := by unfold Footprint; infer_instance

def ImportSite.Valid (p : ImportSite) (s : Scan x b) (ref : Bool) (u : Use) :=
  let a := p.access
  Caller s ref p.caller ∧ Footprint p.caller.label u ∧
  a.pc = p.caller.pc u.field ∧ a.Installed s.obj s.rows u true ∧
  Code s.obj s.rows (a.field u) 4 ∧
  (a.model u = .gd →
    Imported s.obj a.helper TlsUse.service ∧
    Branch s.obj s.rows (a.pc+8) (TlsUse.viaGot u.callKind) a.cell a.helper)

instance (p : ImportSite) (s : Scan x b) (ref u) : Decidable (p.Valid s ref u) := by
  unfold ImportSite.Valid
  infer_instance

def ImportSite.uses (p : ImportSite) (u : Use) (r : Record) :=
  let a := p.access
  r.index == a.sym && r.addend == 0 &&
  match a.model u with
  | .gd => (!r.plt && ((r.offset == a.slot && r.kind == 16) ||
      (r.offset == a.slot+8 && r.kind == 17)))
  | .ie => r.offset == a.slot && r.kind == 18 && !r.plt
  | .desc => r.offset == a.slot && r.kind == 36 && r.plt == a.plt

structure Imports (c : Locals s v ref) where
  hits : List (Use × ImportSite)
  allSites : hits.map Prod.fst = x.imports
  valid : ∀ p ∈ hits, p.2.Valid s ref p.1
  covered : ∀ r ∈ s.rows, tlsRow r = true → Accounted c r ∨
    hits.any (fun p => p.2.uses p.1 r) = true

def imports (c : Locals s v ref) : Except String (Imports c) := do
  let syms := s.syms
  let hits ← x.imports.mapM fun u => do
    let f ← findCaller x s.obj syms ref u.start u.stop
    return (u, ImportSite.mk f (TlsCompare.atPC s.obj s.rows u (f.pc u.field)))
  let ⟨all⟩ ← Extended.require (hits.map Prod.fst = x.imports) "missing TLS use"
  let ⟨valid⟩ ← Extended.require (∀ p ∈ hits, p.2.Valid s ref p.1) "changed imported TLS caller or slot"
  let ⟨covered⟩ ← Extended.require (∀ r ∈ s.rows, tlsRow r = true → Accounted c r ∨
    hits.any (fun p => p.2.uses p.1 r) = true) "unexpected executable TLS request"
  return ⟨hits,all,valid,covered⟩

end LinkReference.Dynamic.RuntimeCompare
