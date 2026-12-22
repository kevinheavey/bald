import PeLinkRead

/-! Read a file named on the command line, which may be a library. The walk
over an archive knows nothing of COFF and belongs in the core once another
format needs it. -/
namespace PeLink
open CoreLink

def digits (s : String) : Option Nat :=
  if s.isEmpty then none else s.toList.foldlM (fun n c => if c.isDigit then some (10*n+c.toNat-48) else none) 0

def trimmed (b : ByteArray) (p width : Nat) : String :=
  (spell (b.extract p (p+width))).trimAsciiEnd.toString

/-- A row of the long name table ends in a zero byte from Microsoft's tools
and in `/` and a newline from GNU's. -/
def tableName (table : ByteArray) (offset : Nat) : Result String :=
  if table.size ≤ offset then .error s!"no long member name at {offset}"
  else .ok (spell (table.extract offset (stop offset)))
where
  stop (p : Nat) : Nat :=
    if p < table.size then
      let c := table.get! p
      if c == 0 || c == 10 || (c == 47 && table.get! (p+1) == 10 && p+1 < table.size) then p
      else stop (p+1)
    else table.size
  termination_by table.size-p

/-- Symbol indexes, which the walk skips. -/
def isIndex (name : String) : Bool :=
  name.isEmpty || name == "/" || name == "/SYM64/" || name == "/<ECSYMBOLS>/" ||
  name.startsWith "__.SYMDEF"

def memberName (table data : ByteArray) (name : String) : Result (String × ByteArray) := do
  if name.startsWith "#1/" then
    let some n := digits (name.drop 3).toString | .error s!"bad member name {name}"
    require (n ≤ data.size) "truncated member name"
    return (spell (data.extract 0 (findZero data 0 n)),data.extract n data.size)
  if name.startsWith "/" then
    let some offset := digits (name.drop 1).toString | .error s!"bad member name {name}"
    return (← tableName table offset,data)
  return (if name.endsWith "/" then (name.dropEnd 1).toString else name,data)

/-- The members from the header at `p`. The last one may lack its padding. -/
def membersFrom (path : String) (b : ByteArray) (p : Nat) (table : ByteArray) (done : Array Member) :
    Result (Array Member) :=
  if p < b.size then do
    require (p+60 ≤ b.size && (b.extract (p+58) (p+60)).toList == [96,10]) s!"bad member header at {p}"
    let name := trimmed b p 16
    let some size := digits (trimmed b (p+48) 10) | .error s!"bad member size at {p}"
    let data ← slice b (p+60) size
    let next := p+60+size+size%2
    if name == "//" then membersFrom path b next data done
    else if isIndex name then membersFrom path b next table done
    else
      let (name,data) ← memberName table data name
      membersFrom path b next table (done.push { name, path := s!"{path}({name})", offset := p, data })
  else .ok done
termination_by b.size-p

def readArchive (path : String) (b : ByteArray) : Result (Array Input) := do
  let members ← label path (membersFrom path b 8 .empty #[])
  members.mapM fun m =>
    match foreign m.data with
    | some reason => .ok (.other m.path reason)
    | none => readMember m.path m.data

def readInput (path : String) (b : ByteArray) (whole : Bool := false) : Result Input := do
  let magic := spell (b.extract 0 8)
  if magic == "!<arch>\n" then return .archive path (← readArchive path b) whole
  require (magic != "!<thin>\n") s!"{path}: thin archives are unsupported"
  match foreign b with
  | some reason => .error s!"{path}: {reason}"
  | none => readMember path b

end PeLink
