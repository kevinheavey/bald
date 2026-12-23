import PeLinkRead
import PeLinkImageCheck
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

/-- What an import library for a DLL would hold: a record for each name that
it exports. A name for data can only be used through its slot. -/
def _root_.PeLink.View.offers (v : View) (path library : String) : List Input :=
  -- i386 symbols have an underscore that the exported names lack, unless the name shows that it is complete.
  let decorated := fun (name : String) =>
    if v.machine != .i386 || name.startsWith "@" || name.startsWith "?" || name.startsWith "_" && name.contains '@' then name else "_" ++ name
  v.exports.toList.flatMap fun e =>
    let code := match e.target with
      | .forward _ => true
      | .address a => v.regions.any fun r => r.execute && r.address ≤ a && a < r.address+r.size
    e.names.map fun name => .import
      { path := s!"{path}({name})", machine := v.machine, library, symbol := decorated name
        kind := if code then .code else .data, source := .named name 0 }

/-- MinGW linkers take a DLL in place of its import library. -/
def readLibrary (path : String) (b : ByteArray) : Result Input := label path do
  let v ← inspect b
  require v.1.library "a program cannot be linked against"
  let some name := v.1.exportName | throw "a DLL without exports"
  return .archive path (v.1.offers path name).toArray false

def readInput [Disk m] (path : String) (b : ByteArray) (whole : Bool := false) : m Input := do
  if Archive.recognizes b then
    return .archive path (← Disk.lift (readMembers (← Archive.load path b))) whole (secondIndex b)
  if b.extract 0 2 == plain "MZ" then return ← Disk.lift (readLibrary path b)
  match foreign b with
  | some reason => Disk.fail s!"{path}: {reason}"
  | none => Disk.lift (readMember path b)

end PeLink
