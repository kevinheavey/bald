import LinkReferenceDynamicRuntimeProviders
import LinkReferenceDynamicTlsScope

/-! Rebuild the search order for each mixed application. Only direct
dependencies can be replaced. Retain the original runtime-only files
and discover them through the new graph, even when they have no TLS. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open TlsUse.Dependencies

def original (x : Subject) : TlsUse.Image :=
  match x.input with
  | .mixed y _ => y.consumer
  | .executable y =>
    ⟨y.job,[],[],[],y.job.needed.filter (!x.system ·),TlsUse.service :: TlsStartup.runtimeImports y.rust⟩

def supply (x : Subject) (libs : List ByteArray) : Except String TlsUse.Image := do
  let app := original x
  if libs.isEmpty then return app
  let ds ← TlsUse.inventory x.job.soname libs
  need (ds.direct == app.direct) "different runtime dependency order"
  need (ds.modules.map (·.name) == app.modules.map (·.name)) "different TLS module order"
  let retained := app.job.libraries.drop (app.direct.length - app.modules.length)
  let sources := snapshots ds.ordinary (retained.map (·.bytes))
  return {app with modules := ds.modules, job := {app.job with libraries := sources}}

structure Group (app : TlsUse.Image) (root : Image) extends Graph app root where
  batches : List (List Runtime.Cell)
  lowered : libs.mapM (batch app root libs) = .ok batches
  safe : Runtime.valid batches.flatten
  reserved : Runtime.protects (root::libs) batches.flatten

def group (app : TlsUse.Image) (root : Image) : Except String (Group app root) := do
  let g ← graph app root
  let libs := g.libs
  let os := root::libs
  let ⟨batches,lowered⟩ ← Extended.witness (libs.mapM (batch app root libs))
  let ⟨safe⟩ ← Extended.require (Runtime.valid batches.flatten) "overlapping library writes"
  let ⟨reserved⟩ ← Extended.require (Runtime.protects os batches.flatten) "reserved library slot"
  return ⟨g,batches,lowered,safe,reserved⟩

end LinkReference.Dynamic.RuntimeCompare.Application
