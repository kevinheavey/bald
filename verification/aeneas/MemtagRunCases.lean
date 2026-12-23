import Aarch64Memtag

/-! Observations on short runs of tagged globals. A changed operation must change one. -/
open Aeneas Aeneas.Std Result bald_aarch64_memtag
namespace MemtagRunCases

def bytes (v : alloc.vec.Vec Std.U8) : List Nat := v.val.map (·.val)

def wide (v : Std.U64) : Option (List Nat) :=
  match (uleb v (alloc.vec.Vec.new Std.U8)).match with
  | .ok v => some (bytes v)
  | _ => none

def TagShift := wide 16384#u64

/-- One entry after a range which ends at 32. -/
def one (address size : Std.U64) : Option (List Nat) :=
  match (encode_descriptor address size 32#u64 (alloc.vec.Vec.new Std.U8)).match with
  | .ok (.Ok _, _, v) => some (bytes v)
  | _ => none

def TagStep := one 48#u64 16#u64
def ELF4 := one 48#u64 128#u64
def TagCount := one 48#u64 256#u64

/-- The second size is not a multiple of a granule. -/
def odd : Slice (Std.U64 × Std.U64) := .from [(32#u64, 32#u64), (64#u64, 8#u64)] (by
  have := Std.Usize.max_def; simp; scalar_tac)

def all (entries : Slice (Std.U64 × Std.U64)) : Option (List Nat) :=
  match (encode_descriptors (core.iter.traits.iterator.IteratorSliceIter (Std.U64 × Std.U64)) { clone := fun x => ok x }
      ⟨entries, 0⟩ 2#usize).match with
  | .ok (.Ok v) => some (bytes v)
  | _ => none

def ELF5 := all odd

/-- The last two are aliases, and lie before the first. -/
def mixed : Slice (Std.U64 × Std.U64) := .from [(64#u64, 16#u64), (32#u64, 16#u64), (32#u64, 16#u64)] (by
  have := Std.Usize.max_def; simp; scalar_tac)

def TagSort := all mixed
def TagAlias := all mixed

end MemtagRunCases
