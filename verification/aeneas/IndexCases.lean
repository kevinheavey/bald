import ElfReplaceIndex

/-! A table of a local, a weak undefined, an unnamed and a defined symbol. -/
open Aeneas Aeneas.Std Result bald_elf_replace_index
namespace IndexCases

instance : Foreign Unit where
  type0 := Unit
  function0 _ _ := ok ()
  function1 _ := ok 7#u64
  function2 := ok ()

def row (at_ info section_ : Std.U8) : List Std.U8 :=
  [at_,0#u8,0#u8,0#u8,info,0#u8,section_,0#u8] ++ List.replicate 16 0#u8

def rows : Slice Std.U8 :=
  .from (row 1#u8 2#u8 1#u8 ++ row 1#u8 32#u8 0#u8 ++ row 9#u8 16#u8 1#u8 ++ row 3#u8 16#u8 1#u8)
    (by have : (row 1#u8 2#u8 1#u8 ++ row 1#u8 32#u8 0#u8 ++ row 9#u8 16#u8 1#u8 ++ row 3#u8 16#u8 1#u8).length = 96 := by decide
        rw [this]; scalar_tac)

def names : Slice Std.U8 := .from [0#u8,97#u8,0#u8,98#u8,0#u8] (by simp; scalar_tac)

/-- Each recorded index with whether it is defined and weak. -/
def listed (first : Std.Usize) : List (Nat × Bool × Bool) :=
  match (indexed ⟨rows,names,first,false⟩).match with
  | .ok (some v) => v.val.map fun g => (g.symbol.val,g.defined,g.weak)
  | _ => []

def IndexBinding := listed 0#usize
def IndexFirst := listed 2#usize

def IndexName : List Nat :=
  match (Global.name ⟨7#u64,3#u32,true,false⟩ rows names).match with
  | .ok (some s) => s.val.map UScalar.val
  | _ => []

def IndexKey : List Nat :=
  match (key 1#u64 2#u32 3#u32).match with
  | .ok x => [x.val / 2^64,x.val / 2^32 % 2^32,x.val % 2^32]
  | _ => []

private def read : core.convert.AsRef (Slice Std.U128) (Slice Std.U128) := ⟨ok⟩

/-- The first match among one row of another hash and two of the queried one. -/
def IndexMatch : Option (Nat × Nat) :=
  match (do
    let a ← key 6#u64 0#u32 1#u32
    let b ← key 7#u64 0#u32 0#u32
    let c ← key 7#u64 4#u32 5#u32
    let found ← matching read (Slice.from [a,b,c] (by simp; scalar_tac)) 7#u64
    core.iter.adapters.map.Map.next
      (core.iter.traits.iterator.IteratorTakeWhile (core.iter.traits.iterator.IteratorSliceIter Std.U128)
        (matching.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared1U128Bool read))
      (matching.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1U128PairUsizeUsize read) found).match with
  | .ok (some (table,position),_) => some (table.val,position.val)
  | _ => none

end IndexCases
