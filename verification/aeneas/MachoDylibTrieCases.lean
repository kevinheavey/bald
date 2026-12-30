import MachoDylib

/-! A small export trie that Bald takes apart. -/
open Aeneas Aeneas.Std Result bald_macho_dylib.bald_macho_export_trie
namespace MachoDylibTrieCases

def slice (l : List Nat) : Slice Std.U8 := if h : l.length ≤ Std.Usize.max then .from (l.map fun v => ⟨BitVec.ofNat _ v⟩) (by simpa using h) else .from [] (by scalar_tac)

/-- All names, those of weak definitions, and those of thread-local variables. -/
def names (b : List Nat) : Option (List (List (List Nat))) :=
  match (decode (slice b)).match with
  | .ok (.Ok n) => some ([n.all,n.weak,n.tlv].map fun l => l.val.map fun x => x.val.map (·.val))
  | _ => none

/-- `a` is weak, `ac` below it is plain and `b` is thread-local. -/
def sample : Option (List (List (List Nat))) := names
  [0,2, 97,0,8, 98,0,15, 2,4,16,1, 99,0,19, 2,1,32,0, 2,0,48,0]

def TrieWeak := sample
def TriePrefix := sample

end MachoDylibTrieCases
