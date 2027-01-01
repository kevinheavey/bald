import ResolveNames

/-! Four symbols of one file: a name, another name, the first name again, and a name with a key. -/
open Aeneas Aeneas.Std Result bald_resolve_names
namespace NumberedNamesCases

/-- It keeps the numbers that it gets. -/
def symbols : number.Symbols (List Nat) where
  enter s _ := ok ((0#usize,4#usize),s)
  identity _ a := ok (match a.val with | 0 | 2 => some (11#u64,1#u32) | 1 => some (22#u64,1#u32) | _ => none)
  number s _ l := ok (s ++ [l.val])

def names : number.Numbers (List (Std.U64 × Std.U32)) where
  find_or_add t c _ keyed added := match t.find? (·.1 = c) with
    | some x => ok (x.2,t,added)
    | none => do
      let l ← keyed + added
      let more ← added + 1#u32
      ok (l,t ++ [(c,l)],more)

/-- The numbers of the first three, after seven names with a key. -/
def NumberedNames : Option (Nat × List Nat) :=
  match (number.number_names symbols names [] [] 1#usize 7#u32).match with
  | .ok (added,s,_) => some (added.val,s)
  | _ => none

/-- Three names, of shards 2, 0 and 2. The first has something for its slot. -/
def file : scatter.Rows Unit Nat where
  counted s i := ok (if i.val = 1 then 0#usize else 2#usize,s)
  next s i := ok (⟨if i.val = 1 then 0#usize else 2#usize,if i.val = 0 then 5#u32 else 0#u32,i.val⟩,s)

/-- The first shard has one name, the third the other two. -/
def ScatteredNames : Option (Nat × List Nat × List Nat) :=
  match (do
    let (_,s) ← scatter.count_shards file () 3#usize
    scatter.scatter file s 3#usize (Array.make 17#usize ([0#u32] ++ List.replicate 2 1#u32 ++ List.replicate 14 3#u32) (by simp))
      (Slice.from [9,9,9] (by scalar_tac)) (Slice.from [0#u32,0#u32,0#u32] (by scalar_tac)) : Result (Std.U16 × Unit × Slice Nat × Slice Std.U32)).match with
  | .ok (empty,_,sorted,slots) => some (empty.val,sorted.val,slots.val.map (·.val))
  | _ => none

/-- The same file shares the array with other files. Only slots 1, 4 and 5 belong to it. -/
def ScatteredNeighbors : Option (List Nat) :=
  let starts := Array.make 17#usize ([1#u32,2#u32,4#u32] ++ List.replicate 14 6#u32) (by simp)
  let batch : Slice Nat := Slice.from [70,71,72,73,74,75,76,77] (by scalar_tac)
  let slots := Slice.from [0#u32,0#u32,0#u32] (by scalar_tac)
  match (scatter.scatter file () 3#usize starts batch slots).match with
  | .ok (_,_,sorted,_) => some sorted.val
  | _ => none

end NumberedNamesCases
