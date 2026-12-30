import ArchiveWalk

/-! A small archive that Bald takes apart. -/
open Aeneas Aeneas.Std Result bald_archive_walk
namespace ArchiveWalkCases

def text (s : String) : List Nat := s.toList.map (·.toNat)
def spaced (s : String) (n : Nat) : List Nat := text s ++ List.replicate (n-s.length) 32

def file (called : String) (data : List Nat) : List Nat :=
  spaced called 48 ++ spaced (toString data.length) 10 ++ [96,10] ++ data ++ List.replicate (data.length%2) 10

def slice (l : List Nat) : Slice Std.U8 := if h : l.length ≤ Std.Usize.max then .from (l.map fun v => ⟨BitVec.ofNat _ v⟩) (by simpa using h) else .from [] (by scalar_tac)

/-- The place, the name and the contents of each member, or what is wrong. -/
def found (entries : List (List Nat)) : Option (List (Nat × List Nat × List Nat)) :=
  let data := slice (text "!<arch>\n" ++ entries.flatten)
  match (walk data false true).match with
  | .ok (.Ok w) => w.members.val.mapM fun p => match (member data p w.long_names).match with
    | .ok (.Ok m) => some (p.1.val,m.name.val.map (·.val),((data.val.drop m.start.val).take m.size.val).map (·.val))
    | _ => none
  | _ => none

/-- The place, the path and the origin of each member of a thin archive. -/
def pointed (entries : List (List Nat)) : Option (List (Nat × List Nat × Option Nat)) :=
  let data := slice (text "!<thin>\n" ++ entries.flatten)
  match (walk data true false).match with
  | .ok (.Ok w) => w.members.val.mapM fun p => match (member data p w.long_names).match,(bald_ar.nested_origin (slice (((data.val.drop p.1.val).take 16).map (·.val)))).match with
    | .ok (.Ok m),.ok o => some (p.1.val,m.name.val.map (·.val),o.map (·.val))
    | _,_ => none
  | _ => none

/-- An index of macOS, a member whose name starts like that of an index, and two with names in their headers. -/
def sample : Option (List (Nat × List Nat × List Nat)) := found
  [file "#1/20" (text "__.SYMDEF SORTED" ++ [0,0,0,0,7,7]),file "#1/12" (text "__.SYMDEF.o" ++ [0,1,2,3]),file "c.o" [4,5],file "d.o/" (List.range 11)]

def ArchiveEven := sample
def ArchiveDigits := sample
def ArchiveFirst := sample
def ArchiveInside := sample
def ArchiveName := sample

/-- Two members whose names are in a table. The second one's comes first there. -/
def tabled : Option (List (Nat × List Nat × List Nat)) := found
  [file "//" (text "a.o/\nb.o/\n"),file "/5" [1,2],file "/0" [3]]
def ArchiveLine := tabled

/-- An index, two paths in a table, and a file and a member of another archive that they lead to. The contents aren't here. -/
def outside : Option (List (Nat × List Nat × Option Nat)) := pointed
  [file "/" [0,0,0,0],file "//" (text "a.o/\nl.a/\n"),(file "/0" [1,2]).take 60,(file "/5:68" [3,4]).take 60]
def ArchiveThinIndex := outside
def ArchiveOrigin := outside

end ArchiveWalkCases
