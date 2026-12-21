import Dense

/-! Use an occupied slot at each end of a range. Keep successful
lookups of an empty slot distinct from runtime failures. -/
open Aeneas Aeneas.Std Result dense
namespace Ragged.DenseCases

def bounds (lo hi : Std.U64) (n : Std.Usize) : Option (Option (Nat × Nat)) :=
  match (DenseRange.with_bounds Std.U8 lo hi n).match with
  | .ok table => some (table.map fun t => (t.base.val,t.entries.val.length))
  | _ => none

def table : DenseRange Std.U8 :=
  ⟨8#u64,alloc.vec.Vec.from [some 1#u8,none,some 2#u8] (by scalar_tac)⟩

def observe (run : Result (Option Std.U8 × DenseRange Std.U8)) :=
  match run.match with
  | .ok (reply,t) => some (reply.map UScalar.val,t.entries.val.map (Option.map UScalar.val))
  | _ => none

def MEM10.span := bounds 8#u64 10#u64 3#usize
def MEM10.width := MEM10.span
def MEM10 := MEM10.span
def MEM10.fill := MEM10.span
def MEM10.base := MEM10.span
def MEM10.index := match (DenseRange.index table 10#u64).match with
  | .ok i => some (i.map UScalar.val)
  | _ => none
def MEM10.read := match (DenseRange.get table 10#u64).match with
  | .ok x => some (x.map UScalar.val)
  | _ => none
def MEM10.replace := observe (DenseRange.insert table 10#u64 4#u8)
def MEM10.store := MEM10.replace
def MEM10.delete := observe (DenseRange.remove table 10#u64)
def MEM10.keep := MEM10.delete
end Ragged.DenseCases
