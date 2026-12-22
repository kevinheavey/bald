module
public import Aeneas
@[expose] public section

/-! The lookup reads only the candidate sequence for the requested
hash. It carries the allocator and the other tables unchanged. -/
open Aeneas
namespace ArchiveProbe

structure core.ptr.non_null.NonNull (T : Type) where token : Nat
structure std.collections.hash.map.HashMap (K V S A : Type) where token : Nat
structure bald_resolve_lazy_buffers.Slots (T : Type) where token : Nat
structure bald_resolve_lazy_providers.MemberIndex where token : Nat
structure bald_resolve_queries.NameQueries where token : Nat
structure bald_resolve_scan_order.ScanOrder where token : Nat

structure hashbrown_1.table.HashTable (T A : Type) where
  candidates : Std.U64 → List T

end ArchiveProbe
