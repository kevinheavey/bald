import LinkReferenceDynamicRuntimeProviders
import LinkReferenceDynamicTlsScope

/-! Rebuild the search order for each mixed application. After
the direct providers, the candidate may replace the entire set of
runtime-only files. Discover those dependencies through its own graph. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open TlsUse.Dependencies

def original (x : Subject) : TlsUse.Image :=
  match x.input with
  | .mixed y _ => y.consumer
  | .executable y =>
    ⟨y.job,[],[],[],[],y.job.needed.filter (!x.system ·),TlsUse.service :: TlsStartup.runtimeImports y.rust⟩

def runtimeOnly (app : TlsUse.Image) :=
  (app.job.libraries.drop (app.direct.length - app.modules.length)).map (·.bytes)

def identities (files : List ByteArray) : Except String (List Name) :=
  files.mapM fun b => do return (← readDir b).soname

def replaceRuntime (retained extra : List ByteArray) : Except String (List ByteArray) := do
  if extra.isEmpty then return retained
  let names ← identities extra
  let originalNames ← identities retained
  need (decide (names.Perm originalNames)) "different runtime-only dependencies"
  return extra

/-- The split is fixed by the original link. An indirect dependency
cannot become a direct import or take a direct TLS module number. -/
def supply (x : Subject) (libs : List ByteArray) : Except String TlsUse.Image := do
  let app := original x
  if libs.isEmpty then return app
  let ds ← TlsUse.inventory x.job.soname (libs.take app.direct.length)
  need (ds.direct == app.direct && ds.ordinary.length == app.direct.length - ds.modules.length)
    "different runtime dependency order"
  need (ds.modules.map (·.name) == app.modules.map (·.name)) "different TLS module order"
  let extra ← replaceRuntime (runtimeOnly app) (libs.drop app.direct.length)
  let files := snapshots ds.ordinary extra
  return {app with modules := ds.modules, job := {app.job with libraries := files}}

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
