import PeResources
import ByName

/-! A `.res` file with two resources, and an object with one. -/
open Aeneas Aeneas.Std Result bald_pe_resources bald_pe_resource_values
namespace ResourceJoinCases

def resource (n : Std.U32) : bald_pe_resources_read.Resource := ⟨.Id 3#u32,.Id 1#u32,n,.from [] (by simp),1252#u32⟩
def file : alloc.vec.Vec bald_pe_resources_read.Resource := .from [resource 7#u32,resource 8#u32] (by simp; scalar_tac)
def object : alloc.vec.Vec bald_pe_resources_read.Resource := .from [resource 9#u32] (by simp; scalar_tac)

by_name Foreign Unit where
  else Unit

/-- The merge here writes the source and the language of each piece, and says that the last clashes with the first. -/
def merged (pieces : Slice merge.Piece) : merge.Merged :=
  ⟨if h : (pieces.val.flatMap fun p => [p.source.val,p.language.val]).length ≤ Std.Usize.max then
      some (.from ((pieces.val.flatMap fun p => [p.source.val,p.language.val]).map fun n => ⟨BitVec.ofNat 8 n⟩) (by simpa using h),alloc.vec.Vec.new _) else none,
    .from [(2#usize,0#usize)] (by simp; scalar_tac),none⟩

by_name Calls Unit where
  | bald_pe_resources_read.res_resources := fun _ => ok (some file)
  | bald_pe_resource_values.merge.merge := fun pieces _ => ok (merged pieces)
  | bald_pe_resource_values.object.wrap := fun tree _ _ _ => ok (if h : tree.val.length ≤ Std.Usize.max then some (.from tree.val h) else none)
  | core.option.Option.map_or_else := fun i j o d f => match o with | none => i.call_once d () | some x => j.call_once f x
  | alloc.string.String.new := ok ""
  | P.Insts.CoreOpsFunctionFnOnceTupleString.call_once := fun s _ => s
  | resources.coff.describe := fun _ _ => ok ""
  else by intros; exact fail .panic

def joined := resources.coff.object (.from [alloc.vec.Vec.new _] (by simp; scalar_tac)) (.from [] (by simp)) (.from [("a.o",object)] (by simp; scalar_tac)) 0x8664#u16 0#u32
  (false,false) (alloc.vec.Vec.new _)

/-- Source and language of each piece. -/
def pieces : Option (List Nat) :=
  match joined.match with
  | .ok (some out,_) => some (out.val.map (·.val))
  | _ => none

def JoinLanguage := pieces
def JoinObjects := pieces

end ResourceJoinCases
