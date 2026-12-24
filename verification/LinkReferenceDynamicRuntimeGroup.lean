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

end LinkReference.Dynamic.RuntimeCompare.Application
