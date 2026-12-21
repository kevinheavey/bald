import LinkReferenceDynamicTlsMemory
import DynRuntimeTls

/-! Static placement of private and imported TLS. Reopen the consumer with actual
loader module numbers and static offsets. Resolve each physical request
independently, even when different models for a symbol are far apart.
The caller determines ordinary relocations and lazy binding policy. -/
namespace LinkReference.Dynamic.TlsUse
open Relr.Dynamic.Runtime (Action Record Config)
open Relr.Dynamic.Tls (Block Binding lookup)
open Relr.Elf (peek)

namespace Runtime

def lower (x : TlsUse.Image) (o : Relr.Dynamic.Mixed.Image) (cfg : Config)
    (own : Nat) (other : Record → Action) (r : Record) : Except String Relr.Dynamic.Runtime.Cell := do
  if ![16,17,18,36].contains r.kind then return ⟨r.offset,other r⟩
  if r.index == 0 && r.kind == 16 then
    return ⟨r.offset,.data (Relr.Dynamic.Runtime.word own)⟩
  let some s := o.raw[r.index]? | throw "missing TLS import"
  let some w := lookup x.modules s.name | throw "missing TLS provider"
  let block : Block := ⟨0,w.id,w.delta,[]⟩
  let data := Relr.Dynamic.Runtime.Group.encoding cfg block r w.value
  return ⟨r.offset,.data data⟩

variable {x : TlsUse.Image} {b : ByteArray} {cfg : Config}

def Supplied (m : Relr.Dynamic.Tls.Module) :=
  (Relr.Dynamic.Tls.provider m.file m.id m.delta).toOption = some m ∧
    m.segment.memsz < 2^64 ∧ ∀ s ∈ m.defs, s.value < m.segment.memsz

instance (m) : Decidable (Supplied m) := by
  unfold Supplied
  infer_instance

def Verified (c : Certificate x b) :=
  (x.modules.map (·.id)).Nodup ∧ (∀ m ∈ x.modules, Supplied m) ∧
  ∀ u ∈ x.sites, Safe x c.obj b.size (field x.layout.spots u) 4

instance (c : Certificate x b) : Decidable (Verified c) := by
  unfold Verified
  infer_instance

def PrivateId (x : TlsUse.Image) (own : Nat) :=
  x.localSites.isEmpty = false → 0 < own ∧ own < 2^64 ∧ own ∉ x.modules.map (·.id)

instance (x own) : Decidable (PrivateId x own) := by
  unfold PrivateId
  infer_instance

structure Trace (c : Certificate x b) (cfg : Config) where
  own : Nat
  other : Record → Action
  cells : List Relr.Dynamic.Runtime.Cell
  compiled : (requests x).mapM (lower x c.obj cfg own other) = .ok cells
  schedule : Schedule x cells
  safe : Relr.Dynamic.Runtime.valid cells
  privateId : PrivateId x own
  verified : Verified c
  bound : 0 < cfg.descriptor ∧ cfg.descriptor < 2^64

def trace (c : Certificate x b) (cfg : Config) (other : Record → Action) (own := 0) :
    Except String (Trace c cfg) := do
  match h : (requests x).mapM (lower x c.obj cfg own other) with
  | .error e => throw e
  | .ok cells =>
    if schedule : (cells.map fun d => (d.site,d.size)) = (requests x).map fun r => (r.offset,width r) then
      if safe : Relr.Dynamic.Runtime.valid cells then
        if checked : Verified c then
          if unique : PrivateId x own then
            if bound : 0 < cfg.descriptor ∧ cfg.descriptor < 2^64 then
              return ⟨own,other,cells,h,List.Perm.of_eq schedule,safe,unique,checked,bound⟩
            throw "invalid static descriptor resolver"
          throw "missing or conflicting private TLS module number"
        throw "invalid module placement or instruction mapping"
      throw "overlapping TLS and ordinary cells"
    throw "incorrect relocation footprint"

def Trace.mem {c : Certificate x b} (t : Trace c cfg) (history : List Relr.Dynamic.Runtime.Call) :=
  Relr.Dynamic.Runtime.loaded (initial c) t.cells history

def readAddress (model : Model) (mem : Relr.Store.File) (p : Nat) (bs : List Block)
    (tp resolver : Nat) : Option Nat :=
  let a := peek 8 mem p
  let d := peek 8 mem (p+8)
  match model with
  | .gd => Relr.Dynamic.Tls.gd bs tp a d
  | .ie => some (Relr.Dynamic.Tls.ie tp a)
  | .desc => Relr.Dynamic.Tls.runDesc resolver tp (a,d)

end Runtime
end LinkReference.Dynamic.TlsUse
