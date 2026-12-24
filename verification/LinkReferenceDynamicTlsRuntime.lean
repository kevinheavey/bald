import LinkReferenceDynamicTlsLibraryProofs
import LinkReferenceDynamicTlsConsumerProofs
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

variable {b : ByteArray} {cfg : Config}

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
