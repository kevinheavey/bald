import CoreLinkDisk
import SystemLinkInput

/-! Find the libraries that a link only needs through others, as GNU ld does. The program does not load
them itself. But they can ask for its names, and define names that other libraries ask for. -/
namespace LinkReference.Needed
open CoreLink (Disk)
open SystemLink (Machine SharedFile)

structure Search where
  machine : Machine
  sysroot : String := ""
  /-- The values of -rpath-link and -rpath. -/
  links : List String := []
  runs : List String := []
  /-- The usual directories, without those of -L. -/
  dirs : List String := []

/-- `$ORIGIN` is the directory of the library that needs the other one, whoever gives the path. -/
def expand (m : Machine) (from_ : SharedFile) (dir : String) : String :=
  "/".intercalate <| (dir.splitOn "/").map fun part =>
    if ["$ORIGIN","${ORIGIN}"].contains part then ((System.FilePath.mk from_.path).parent.getD ".").toString
    else if ["$LIB","${LIB}"].contains part then if m.word == 8 then "lib64" else "lib"
    else part

/-- The directories of a search path. An empty one is the current directory. -/
def split (path : String) : List String := if path.isEmpty then [] else path.splitOn ":"

/-- Where a library can be, the best place first. -/
def places (s : Search) (from_ : SharedFile) (name : String) : List String :=
  if name.startsWith "/" then [name] else
    let inside := fun (dir : String) => if dir.startsWith "/" then s.sysroot ++ dir else dir
    let dirs := s.links.flatMap split ++ ((s.runs ++ from_.runpath.toList).flatMap split).map inside ++ s.dirs
    dirs.map fun dir => if dir.isEmpty then name else expand s.machine from_ dir ++ "/" ++ name

/-- A library for this machine. It keeps the name by which the other library asks for it. -/
def read (s : Search) (name path : String) (b : ByteArray) : Option SharedFile :=
  match SharedFile.read path name b with
  | .ok lib => if lib.machine == s.machine then some {lib with soname := name} else none
  | .error _ => none

/-- Any other file is passed over. -/
def load [Disk m] (s : Search) (name path : String) : m (Option SharedFile) := do
  if ← Disk.present path then return read s name path (← Disk.read path)
  return none

def first [Disk m] (s : Search) (name : String) : List String → m (Option SharedFile)
  | [] => return none
  | path::paths => do
    match ← load s name path with
    | some lib => return some lib
    | none => first s name paths

/-- Follow the needed names, breadth first. A name that is not found stays open. -/
def follow [Disk m] (s : Search) : Nat → List SharedFile → List (SharedFile × String) → m (List SharedFile)
  | _, known, [] => return known
  | 0, _, _ => Disk.fail "too many needed libraries"
  | fuel+1, known, (from_,name)::rest => do
    if known.any (·.soname == name) then follow s fuel known rest else
    match ← first s name (places s from_ name) with
    | none => follow s fuel known rest
    | some lib => follow s fuel (known ++ [lib]) (rest ++ lib.needed.map (lib,·))

/-- The libraries that these ones need, directly or through others, apart from themselves. -/
def libraries [Disk m] (s : Search) (known : List SharedFile) : m (List SharedFile) := do
  return (← follow s 100000 known (known.flatMap fun lib => lib.needed.map (lib,·))).drop known.length

end LinkReference.Needed
