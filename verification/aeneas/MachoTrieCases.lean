import MachoTrieNode

open Aeneas Aeneas.Std Result
open bald_macho_trie_node
namespace MachoTrieCases

def list {α : Type} (l : List α) (short : l.length ≤ Std.Usize.max) : Slice α := .from l short
def vec {α : Type} (l : List α) (short : l.length ≤ Std.Usize.max) : alloc.vec.Vec α := .from l short

/-- The end of what is written, and the buffer. -/
def seen (r : Result (Std.Usize × Slice Std.U8)) : Option (Nat × List Nat) :=
  match r.match with
  | .ok (q,x) => some (q.val,x.val.map (·.val))
  | _ => none

def zeros (n : Nat) (h : n ≤ 64) : Slice Std.U8 := list (List.replicate n 0#u8) (by simp; scalar_tac)

/-- The least number of two bytes. -/
def TrieNumber := seen (put_uleb (zeros 3 (by decide)) 0#usize 128#u64)
/-- A position that takes five bytes. -/
def TrieWide := seen (put_wide (zeros 5 (by decide)) 0#usize 0x7ffffffff#u64)
/-- The least number that takes three bytes. -/
def TrieSize : Option Nat :=
  match (uleb_size 16384#u64).match with
  | .ok x => some x.val
  | _ => none
/-- A re-export under another name, from the second library. -/
def TrieReexport := seen (put_node (zeros 8 (by decide)) 0#usize (some ⟨8#u64,2#u64,some (list [97#u8] (by scalar_tac))⟩)
  (list [] (by simp)) (list [] (by simp)) false)
/-- A node that leads to the second position. -/
def TrieBelow := seen (put_node (zeros 6 (by decide)) 0#usize none
  (list [(list [97#u8] (by scalar_tac),1#usize)] (by scalar_tac)) (list [7#usize,9#usize] (by scalar_tac)) false)
/-- A weak re-export. -/
def TrieFlags : Option Nat :=
  match (export_flags 0#u64 true true).match with
  | .ok x => some x.val
  | _ => none

/-- A name, and a node above it. -/
def nodes : Slice Node := list
  [⟨some ⟨0#u64,1#u64,none⟩,vec [] (by simp)⟩,
   ⟨none,vec [(list [97#u8] (by scalar_tac),0#usize)] (by scalar_tac)⟩] (by scalar_tac)

/-- Where the two nodes are, and their end. -/
def TrieLayout : Option (Nat × List Nat) :=
  match (lay_out nodes (list [0#usize,1#usize] (by scalar_tac)) (list [0#usize,0#usize] (by scalar_tac)) 200#usize).match with
  | .ok (q,x) => some (q.val,x.val.map (·.val))
  | _ => none
def TrieRun := seen (put_nodes (zeros 13 (by decide)) nodes (list [0#usize,1#usize] (by scalar_tac))
  (list [3#usize,4#usize] (by scalar_tac)))
/-- A node appended after a byte. -/
def TrieAppend : Option (List Nat) :=
  match (append_node (vec [5#u8] (by scalar_tac)) (list [] (by simp))
    (list [(list [97#u8] (by scalar_tac),0#usize)] (by scalar_tac)) (list [7#usize] (by scalar_tac)) true).match with
  | .ok (_,x) => some (x.val.map (·.val))
  | _ => none
/-- An export at the first address of the image. -/
def TrieTerminal : Option (List Nat) :=
  match (terminal_bytes 4#u64 0#u64).match with
  | .ok x => some (x.val.map (·.val))
  | _ => none

end MachoTrieCases
