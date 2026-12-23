import MachoUnwindWrite

/-! Kept and added entries at the same addresses, sent to a list. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write
namespace UnwindMergeCases

abbrev Item := bald_macho_unwind_table.UnwindEntry

def items : core.iter.traits.iterator.Iterator (List Item) Item where
  next
    | [] => ok (none,[])
    | x :: rest => ok (some x,rest)

def list : core.iter.traits.collect.IntoIterator (List Item) Item (List Item) where
  iteratorInst := items
  into_iter := ok

/-- Refuse the first entry that differs from the expected order. -/
def expect : core.ops.function.FnMut (List Nat) Item Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut
    | n :: rest, x => if x.encoding.val = n then ok ((),rest) else fail .panic
    | [], _ => fail .panic

def sent (kept added : List Item) (order : List Nat) : Option Nat :=
  match (merge_prefix list items expect kept ⟨added,none⟩ order).match with
  | .ok rest => some (rest.iter.length + (rest.peeked.bind id).toList.length)
  | _ => none

def UnwindTie := sent [⟨4#u32,1#u32,none⟩] [⟨4#u32,2#u32,none⟩,⟨5#u32,3#u32,none⟩] [1]
def UnwindFirst := sent [⟨4#u32,0#u32,none⟩] [⟨4#u32,2#u32,none⟩] [2,0]

def UnwindKeep := match (keep ⟨7#u32,0#u32,none⟩ 7#u32).match with
  | .ok b => some b
  | _ => none

/-- A function and its end. -/
def UnwindRepeat : Option Nat :=
  match (compact (.from [⟨4#u32,1#u32,none⟩,⟨8#u32,0#u32,none⟩] (by simp; scalar_tac)) 9#u32).match with
  | .ok r => some r.1.val
  | _ => none

def word (r : Result Std.U32) : Option Nat := match r.match with
  | .ok x => some x.val
  | _ => none

def UnwindNumber := word (linked 0#u32 1#u32 false)
/-- An offset that needs 25 bits. -/
def UnwindFarFrame := word (deferred 50331648#u32 16777217#u32)

end UnwindMergeCases
