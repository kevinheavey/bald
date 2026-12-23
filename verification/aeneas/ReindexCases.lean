import CodeviewReindex

/-! Observations of old type indices and of a function's CodeView record, whose index of the containing scope is at byte 4 and whose type is
at byte 8. -/
open Aeneas Aeneas.Std Result bald_codeview_reindex
namespace ReindexCases

def vec (l : List Std.U32) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : alloc.vec.Vec Std.U32 := .from l h

/-- Whether two tables are sound for 34 types each, with bitmaps of all ones. -/
def checked (types ids : alloc.vec.Vec Std.U32) : Option Bool :=
  let old := vec [4294967295#u32,4294967295#u32]
  match (check_indices (Array.make 2#usize [types,ids]) (Array.make 2#usize [34#usize,34#usize]) (Array.make 2#usize [old,old])).match with
  | .ok (.Ok _,_) => some true
  | .ok (.Err _,_) => some false
  | _ => none

def IndexStale := checked (vec [4096#u32,4129#u32]) (vec [4129#u32])
def IndexRange := checked (vec [4096#u32]) (vec [4130#u32])
def IndexWord := checked (vec [4096#u32,4127#u32]) (vec [])

/-- The two indices of the record after the rewrite, for tables of two indices each. -/
def rewritten (scope type : Std.U8) (refs : List bald_codeview_types.Reference) (h : refs.length ≤ Std.Usize.max) : Option (Option (List Nat)) :=
  let record : Std.Array Std.U8 12#usize := Array.make 12#usize [14#u8,0#u8,1#u8,22#u8,scope,16#u8,0#u8,0#u8,type,16#u8,0#u8,0#u8]
  match (rewrite_references record.to_slice (Array.make 2#usize [vec [4103#u32,0#u32],vec [4097#u32,4105#u32]]) (alloc.vec.Vec.new _) (.from refs h)).match with
  | .ok (.Ok _,out) => some (some ([4,8].map fun k => ((out.val.drop k).take 4).foldr (fun b rest => b.val + 256 * rest) 0))
  | .ok (.Err _,_) => some none
  | _ => none

def RefSpace := rewritten 1#u8 0#u8 [⟨4#u16,.Id⟩,⟨8#u16,.Type⟩] (by simp; scalar_tac)
/-- A reference that occurs twice counts from the old index both times. -/
def RefTwice := rewritten 0#u8 0#u8 [⟨4#u16,.Id⟩,⟨4#u16,.Id⟩] (by simp; scalar_tac)
def RefGone := rewritten 0#u8 1#u8 [⟨8#u16,.Type⟩] (by simp; scalar_tac)

end ReindexCases
