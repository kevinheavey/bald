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

end NumberedNamesCases
