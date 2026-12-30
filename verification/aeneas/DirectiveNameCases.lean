import CoffDirectiveOption

/-! The kinds of some names, a search among them, and values of options. -/
open Aeneas Aeneas.Std Result bald_coff_directive_option
namespace DirectiveNameCases

private def bytes (s : String) : Slice Std.U8 :=
  let l := s.toList.map fun c => (⟨BitVec.ofNat 8 c.toNat⟩ : Std.U8)
  if h : l.length ≤ Std.Usize.max then .from l h else .from [] (by simp)

private def number (s : String) : Option Nat := match (DirectiveOption.of (bytes s)).match with
  | .ok (some k) => match (DirectiveOption.mask k).match with | .ok m => some m.val | _ => none
  | _ => none

def KindName : List (Option Nat) := ["EXPORT","Merge","exports",""].map number

/-- Names one by one. -/
private def names : core.iter.traits.collect.IntoIterator (List (Slice Std.U8)) (Slice Std.U8) (List (Slice Std.U8)) where
  iteratorInst := { next := fun l => match l with | [] => ok (none,[]) | x::l => ok (some x,l), size_hint := fun _ => ok (0#usize,none) }
  into_iter := ok

private def listed (it : core.iter.adapters.filter_map.FilterMap (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U8)) DirectiveKinds.positions.closure) : Nat → List Nat
  | 0 => []
  | n+1 => match (core.iter.adapters.filter_map.FilterMap.next (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter Std.U8))
      DirectiveKinds.positions.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1U8OptionPairUsizeDirectiveOption it).match with
    | .ok (some x,it) => x.1.val :: listed it n
    | _ => []

/-- Where the options with these bits are among some names. -/
private def places (options : Std.U32) : List Nat :=
  match (DirectiveKinds.of names (["merge","/","EXPORT","export","Merge","section"].map bytes)).match with
  | .ok t => match (DirectiveKinds.positions t options).match with | .ok it => listed it 9 | _ => []
  | _ => []

/-- Exports, merges and sections, and an option that no name asks for. -/
def KindPlaces : List (List Nat) := [2#u32,256#u32,130#u32,4#u32].map places

private def codes (s : Slice Std.U8) : List Nat := s.val.map (·.val)

/-- The sides of `A=B`. Neither may be empty, and the first equals sign counts. -/
def PairSides : List (Option (List Nat × List Nat)) := ["a=b","a==b","=b","a=","ab"].map fun s => match (key_value (bytes s)).match with
  | .ok (some (a,b)) => some (codes a,codes b)
  | _ => none

def PairCut := PairSides

/-- Alignments in the ways of C, and the smallest. -/
def AlignRead : List (Option (List Nat × Nat)) := ["x,5","x,0x5","x,010","x,0","x,08",",5"].map fun s => match (common_alignment (bytes s)).match with
  | .ok (some (a,n)) => some (codes a,n.val)
  | _ => none

def AlignLeast := AlignRead

end DirectiveNameCases
