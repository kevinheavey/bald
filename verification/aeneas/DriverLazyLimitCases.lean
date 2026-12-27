import ResolveLazyTable

/-! Stress the length comparison with identical route and confirmation
hashes. Only these controls instantiate the external hash functions. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_table bald_resolve_lazy_shard
namespace DriverLazyLimitCases

local instance : Foreign Unit := ⟨Unit,fun _ => Unit,Unit,Unit⟩
local instance : Calls Unit := ⟨fun _ _ => ok 0#u64,fun _ => ok 0#u64⟩

def aliasRow (n : Std.U32) : LazyEntry := ⟨0#u64,⟨⟨4#usize,by scalar_tac⟩⟩,n⟩

def shard (cap : Std.Usize) (xs : List LazyEntry) :
    hashbrown_1.table.HashTable LazyEntry allocator_api2.stable.alloc.global.Global :=
  ⟨cap, xs, fun _ => xs.attach⟩

def table (cap : Std.Usize) (xs : List LazyEntry) : LazyTable where
  default_guards := ⟨[]⟩
  default_plain := ⟨[]⟩
  plain_versions := ⟨[]⟩
  queries := none
  slots := ()
  shards := alloc.vec.Vec.from [shard cap xs] (by scalar_tac)
  key_ranges := none
  shard_mask := 0#usize
  bloom := alloc.vec.Vec.from (List.replicate 8192 1#u64) (by rw [List.length_replicate]; scalar_tac)
  providers := ⟨[]⟩
  later_definers := none
  order := ()

def pair (cap : Std.Usize) := table cap [aliasRow 1#u32,aliasRow 129#u32]

def limit (t : LazyTable) (n : Std.Usize) : Option Nat :=
  match (t.batch_name_limit n).match with
  | .ok z => some z.val
  | _ => none

def lookup (t : LazyTable) (n : Nat) (fit : n ≤ Std.Usize.max) : Option (Option Nat) :=
  let bytes := Slice.from (List.replicate n 122#u8) (by simpa using fit)
  match (t.entry_by_name () bytes).match with
  | .ok r => some (r.map fun e => e.ordinal.inner.val.val)
  | _ => none

def LazySmall := limit (pair 3#usize) 8191#usize == some Std.Usize.max
def exactLimit := limit (pair 512#usize) 8192#usize
def LazySparse := limit (pair 513#usize) 8192#usize == some Std.Usize.max
def LazyHit := lookup (pair 512#usize) 129 (by scalar_tac)
def longer := lookup (pair 512#usize) 130 (by scalar_tac)
def LazyEmpty := limit (table 0#usize []) 8192#usize
def LazyMiss := (LazyHit, longer)
def LazyExact := (exactLimit, LazySparse, LazyEmpty)
end DriverLazyLimitCases
