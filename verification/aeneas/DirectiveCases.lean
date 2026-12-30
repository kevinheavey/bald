import CoffDirectives

/-! The options that Bald reads in some `.drectve` texts. -/
open Aeneas Aeneas.Std Result bald_coff_directives
namespace DirectiveCases

private def bytes (s : String) : Slice Std.U8 :=
  let l := s.toList.map fun c => (⟨BitVec.ofNat 8 c.toNat⟩ : Std.U8)
  if h : l.length ≤ Std.Usize.max then .from l h else .from [] (by simp)

private def spelled (c : alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)) : String :=
  let l : List Std.U8 := match c with | .Borrowed s => s.val | .Owned v => v.val
  String.ofList (l.map fun (b : Std.U8) => Char.ofNat b.val)

private def run : Nat → Directives → List String
  | 0, _ => ["more"]
  | n+1, d => match (Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next d).match with
    | .ok (some x,d) => (spelled x.name ++ (x.value.map fun v => "=" ++ spelled v).getD "") :: run n d
    | .ok (none,_) => []
    | _ => ["fail"]

private def options (s : String) : String :=
  match (directives (bytes s)).match with | .ok d => "|".intercalate (run 9 d) | _ => "fail"

def DirectivePlain : String := options " /export:f,DATA\t-merge:.a=.b:c lib\x00/x "
def DirectiveQuoted : String := options "/a:\"b c\" \"\" -d:\"\"e \"/f:g h"
def DirectiveMarks : String := options "/a:\"b\"\"c d\" /e"
def DirectiveZero : String := options "/a\x00/b"
def DirectiveEven : String := options "/a:\\\\\\\\\"b c\" /d"
def DirectiveInside : String := options "\"/a:\\\\b \\\\\\\"c\" /d"

end DirectiveCases
