import PeLinkRead
import CoreLinkArchive

/-! Read a file named on the command line, which may be a library. -/
namespace PeLink
open CoreLink

def readMembers (members : Array Member) : Result (Array Input) :=
  members.mapM fun m =>
    match foreign m.data with
    | some reason => .ok (.other m.path reason)
    | none => readMember m.path m.data

def readInput [Disk m] (path : String) (b : ByteArray) (whole : Bool := false) : m Input := do
  if Archive.recognizes b then 
    return .archive path (← Disk.lift (readMembers (← Archive.load path b))) whole
  match foreign b with
  | some reason => Disk.fail s!"{path}: {reason}"
  | none => Disk.lift (readMember path b)

end PeLink
