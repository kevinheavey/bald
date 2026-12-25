import GotTypes

/-! Observations of the words for thread-local entries of the GOT. -/
open Aeneas Aeneas.Std Result bald_got_types
namespace GotWordsCases

def module (shared numbered : Bool) : words.Module := ⟨shared,numbered,0x3000#u64,0x3080#u64,0#u64⟩

/-- A stored number, or the type of a record and its addend. -/
def shown : words.Word → List Nat
  | .Stored n => [n.val]
  | .Loaded .Thread n => [18,n.val]
  | .Loaded .Module n => [16,n.val]
  | .Loaded .Block n => [17,n.val]

def GotWordsThread : List Nat := match ((module true true).thread_offset (.Own 0x3010#u64)).match with
  | .ok w => shown w
  | _ => []

def GotWordsStored : List Nat := match ((module false true).thread_offset (.Own 0x3090#u64)).match with
  | .ok w => shown w
  | _ => []

def GotWordsIndex : List (List Nat) := match ((module false false).index (.Own 0x3010#u64)).match with
  | .ok w => w.val.map shown
  | _ => []

def GotWordsBound : List (List Nat) := match ((module true true).index .Bound).match with
  | .ok w => w.val.map shown
  | _ => []

def GotWordsDescriptor : Nat := match ((module true true).descriptor (.Own 0x3010#u64)).match with
  | .ok n => n.val
  | _ => 0

end GotWordsCases
