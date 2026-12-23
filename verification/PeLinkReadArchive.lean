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

/-- `lib.exe` and `llvm-lib` write a second symbol index, also named `/`. -/
def secondIndex (b : ByteArray) : Bool :=
  let index := fun p => (spell (b.extract p (p+16))).trimAsciiEnd == "/"
  match Archive.step false b none 8 with
  | .ok s => index 8 && index s.next
  | .error _ => false

def readInput [Disk m] (path : String) (b : ByteArray) (whole : Bool := false) : m Input := do
  if Archive.recognizes b then
    return .archive path (← Disk.lift (readMembers (← Archive.load path b))) whole (secondIndex b)
  match foreign b with
  | some reason => Disk.fail s!"{path}: {reason}"
  | none => Disk.lift (readMember path b)

end PeLink
