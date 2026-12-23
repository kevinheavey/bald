import LinkReferenceDynamicTlsScope

/-! The libraries of a program after their own relocations. The program's words have separate checks. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open TlsUse.Dependencies

structure Group (app : TlsUse.Dependencies.Program) (root : Image) extends Graph app root where
  batches : List (List Runtime.Cell)
  lowered : libs.mapM (batch app root libs) = .ok batches
  safe : Runtime.valid batches.flatten
  reserved : Runtime.protects (root::libs) batches.flatten

def group (app : TlsUse.Dependencies.Program) (root : Image) : Except String (Group app root) := do
  let g ← graph app root
  let libs := g.libs
  let os := root::libs
  let ⟨batches,lowered⟩ ← Extended.witness (libs.mapM (batch app root libs))
  let ⟨safe⟩ ← Extended.require (Runtime.valid batches.flatten) "overlapping library writes"
  let ⟨reserved⟩ ← Extended.require (Runtime.protects os batches.flatten) "reserved library slot"
  return ⟨g,batches,lowered,safe,reserved⟩

end LinkReference.Dynamic.RuntimeCompare.Application
