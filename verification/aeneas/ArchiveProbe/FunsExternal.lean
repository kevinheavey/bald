module
public import Aeneas
public import ArchiveProbe.Types
@[expose] public section

/-! The allocator is unreachable on a read. Run the actual Rust
predicate for each candidate, carrying its updated closure. -/
open Aeneas Aeneas.Std Result
namespace ArchiveProbe

open allocator_api2.stable.alloc in
def allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator.deallocate
    (_ : global.Global) (_ : core.ptr.non_null.NonNull Std.U8) (_ : core.alloc.layout.Layout) :
    Result Unit := fail .panic

open allocator_api2.stable.alloc in
def allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator.allocate
    (_ : global.Global) (_ : core.alloc.layout.Layout) :
    Result (core.result.Result (core.ptr.non_null.NonNull (Slice Std.U8)) AllocError) :=
  fail .panic

open bald_resolve_lazy_buffers in
def P.Insts.CoreOpsFunctionFnOnceTupleNonZeroUsizeNonZeroUsizeInnerNameOrdinal.call_once
    (ctor : NameOrdinal → Result NameOrdinal) (x : NameOrdinal) : Result NameOrdinal :=
  ctor x

namespace hashbrown_1.table.HashTable
variable {T A C : Type}

def search (pred : core.ops.function.FnMut C T Bool) (c : C) :
    List T → Result (Option T)
  | [] => ok none
  | x :: xs => do
    let (yes,next) ← pred.call_mut c x
    if yes then ok (some x) else search pred next xs

def impl.find (_ : allocator_api2.stable.alloc.Allocator A)
    (pred : core.ops.function.FnMut C T Bool) (table : HashTable T A)
    (hash : Std.U64) (c : C) : Result (Option T) :=
  search pred c (table.candidates hash)

end hashbrown_1.table.HashTable
end ArchiveProbe
