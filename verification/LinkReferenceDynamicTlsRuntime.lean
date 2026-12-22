import LinkReferenceDynamicTlsMemory
import DynRuntimeTls

/-! Reopen a DSO with private, exported and imported TLS using actual
loader module numbers and static offsets. Resolve each physical request
independently, even when different models for a symbol are far apart.
The caller determines ordinary relocations and lazy binding policy. -/
namespace LinkReference.Dynamic.TlsUse
open Relr.Dynamic.Runtime (Action Record Config)
open Relr.Dynamic.Tls (Block Binding Module lookup)
open Relr.Elf (peek)

namespace Runtime

def lower (ms : List Module) (o : Relr.Dynamic.Mixed.Image) (cfg : Config)
    (own : Nat) (other : Record → Action) (r : Record) : Except String Relr.Dynamic.Runtime.Cell := do
  if ![16,17,18,36].contains r.kind then return ⟨r.offset,other r⟩
  if r.index == 0 && r.kind == 16 then
    return ⟨r.offset,.data (Relr.Dynamic.Runtime.word own)⟩
  if r.index == 0 && (r.kind == 18 || r.kind == 36) then
    let some m := ms.find? (·.id == own) | throw "missing private TLS module"
    let block : Block := ⟨0,own,m.delta,[]⟩
    return ⟨r.offset,.data (Relr.Dynamic.Runtime.Group.encoding cfg block r 0)⟩
  let some s := o.raw[r.index]? | throw "missing TLS symbol"
  let some w := lookup ms s.name | throw "missing TLS provider"
  let block : Block := ⟨0,w.id,w.delta,[]⟩
  let data := Relr.Dynamic.Runtime.Group.encoding cfg block r w.value
  return ⟨r.offset,.data data⟩

variable {x : TlsUse.Image} {b : ByteArray} {cfg : Config}

def Supplied (m : Relr.Dynamic.Tls.Module) :=
  TlsUse.Dso.Provides m ∧
    m.segment.memsz < 2^64 ∧ ∀ s ∈ m.defs, s.value < m.segment.memsz

instance (m) : Decidable (Supplied m) := by
  unfold Supplied
  infer_instance

/-- A public symbol first searches preloaded libraries, then this
DSO's own public definitions, then the direct dependencies. Local
dynamic accesses still use the owner's module ID unconditionally. -/
def modules (c : Certificate x b) (own delta : Nat) (preload : List Module) :=
  let m := Public.self b c.obj own delta
  preload ++ (if m.defs.isEmpty && x.staticSites.isEmpty then [] else [m]) ++ x.modules

def Origin (c : Certificate x b) (own delta : Nat) (m : Module) :=
  TlsUse.Dso.Provides m ∨
    (m = Public.self b c.obj own delta ∧ (m.defs ≠ [] ∨ x.staticSites ≠ []) ∧
      0 < m.id ∧ m.id < 2^64 ∧ m.segment.memsz ≤ m.delta ∧ m.delta < 2^64 ∧
      m.delta % m.align = 0)

instance (c : Certificate x b) (own delta) (m) : Decidable (Origin c own delta m) := by
  unfold Origin
  infer_instance

def Verified (c : Certificate x b) (own delta : Nat) (ms : List Module) :=
  (ms.map (·.id)).Nodup ∧
  (∀ m ∈ ms, Origin c own delta m ∧ m.segment.memsz < 2^64 ∧ ∀ s ∈ m.defs, s.value < m.segment.memsz) ∧
  ∀ u ∈ x.sites, Safe x c.obj b.size (field x.layout.spots u) 4 ∧
    (lookup ms u.slot.name).isSome = true

instance (c : Certificate x b) (own delta) (ms) : Decidable (Verified c own delta ms) := by
  unfold Verified
  infer_instance

def PrivateId (x : TlsUse.Image) (own : Nat) :=
  x.localSites.isEmpty = false → 0 < own ∧ own < 2^64 ∧ own ∉ x.modules.map (·.id)

instance (x own) : Decidable (PrivateId x own) := by
  unfold PrivateId
  infer_instance

structure Trace (c : Certificate x b) (cfg : Config) where
  own : Nat
  delta : Nat
  preload : List Module
  scope : List Module
  ordered : scope = modules c own delta preload
  distinct : own ∉ preload.map (·.id)
  other : Record → Action
  cells : List Relr.Dynamic.Runtime.Cell
  compiled : (requests x).mapM (lower scope c.obj cfg own other) = .ok cells
  schedule : Schedule x cells
  safe : Relr.Dynamic.Runtime.valid cells
  privateId : PrivateId x own
  verified : Verified c own delta scope
  bound : 0 < cfg.descriptor ∧ cfg.descriptor < 2^64

def trace (c : Certificate x b) (cfg : Config) (other : Record → Action) (own := 0)
    (delta := 0) (preload : List Module := []) : Except String (Trace c cfg) := do
  let scope := modules c own delta preload
  match h : (requests x).mapM (lower scope c.obj cfg own other) with
  | .error e => throw e
  | .ok cells =>
    if schedule : (cells.map fun d => (d.site,d.size)) = (requests x).map fun r => (r.offset,x.width r) then
      if safe : Relr.Dynamic.Runtime.valid cells then
        if checked : Verified c own delta scope then
          if unique : PrivateId x own ∧ own ∉ preload.map (·.id) then
            if bound : 0 < cfg.descriptor ∧ cfg.descriptor < 2^64 then
              return ⟨own,delta,preload,scope,rfl,unique.2,other,cells,h,List.Perm.of_eq schedule,
                safe,unique.1,checked,bound⟩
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
