import MachoLinkReadAtoms
import MachoLinkReadDylib
import MachoLinkReadTbd

/-! Reading a file by what its contents say it is, whatever its name. -/
namespace MachoLink
open CoreLink Read

inductive Found where
  | object (file : ObjectFile)
  /-- The library, then those that its stub describes as well. -/
  | libraries (files : Array Library)
  /-- An archive, whose members are read one by one. -/
  | archive (data : ByteArray)
  deriving Inhabited

/-- arm64 objects can be part of an arm64e program, but not the reverse. -/
def Arch.accepts (program object : Arch) : Bool := program == object || program == .arm64e && object == .arm64

/-- `implicit` says that no command names the file. -/
def readFile (path : String) (want : Wanted) (b : ByteArray) (implicit : Bool := false) : Result Found := do
  let data ← label path (choose want.arch b)
  let start := spell (data.extract 0 8)
  if start == "!<arch>\n" then return .archive data
  if start == "!<thin>\n" then throw s!"{path}: thin archives are unsupported for Mach-O"
  if start.startsWith "BC" || (field data 0 4).toOption == some 0x0b17c0de then
    throw s!"{path}: LTO input needs compiling first"
  if isStub data then return .libraries (← Library.readStub path want data implicit)
  let h ← label path (readHeader data)
  if h.kind == 1 then
    let f ← ObjectFile.read path data
    require (want.arch.accepts f.arch) s!"{path}: object is for {archName f.arch}, not {archName want.arch}"
    return .object f
  let library ← Library.readImage path data
  -- Only the names of a library matter, so arm64 and arm64e can mix.
  require (want.arch.accepts h.arch || h.arch.accepts want.arch)
    s!"{path}: library is for {archName h.arch}, not {archName want.arch}"
  return .libraries #[library]

end MachoLink
