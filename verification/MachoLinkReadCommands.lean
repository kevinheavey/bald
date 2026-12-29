import CoreLinkCodec
import MachoLinkInput

/-! The header and load commands that every 64-bit Mach-O file starts with,
and the universal files that hold one Mach-O file or archive for each
architecture. -/
namespace MachoLink.Read
open CoreLink

/-- The NUL-terminated name at `p`, whose NUL must be before `limit`. -/
def name (b : ByteArray) (p limit : Nat) : Result String := do
  let last := findZero b p (min limit b.size)
  require (last < min limit b.size) s!"unterminated name at {p}"
  return spell (b.extract p last)

/-- A name in a field of 16 bytes, which it may fill. -/
def shortName (b : ByteArray) (p : Nat) : String := spell (b.extract p (findZero b p (p+16)))

def bigEndian (b : ByteArray) (p n : Nat) : Result Nat := do
  let mut value := 0
  for i in [:n] do value := 256*value+(← field b (p+i) 1)
  return value

structure Command where
  /-- LC_*. -/
  code : Nat
  /-- The whole command, from its code to its end. -/
  data : ByteArray
  deriving Inhabited

structure Header where
  arch : Arch
  /-- MH_*, for the kind of file and its flags. -/
  kind : Nat
  flags : Nat
  commands : Array Command
  deriving Inhabited

def archName : Arch → String
  | .x64 => "x86_64"
  | .arm64 => "arm64"
  | .arm64e => "arm64e"

def cpuX64 := 0x01000007
def cpuArm64 := 0x0100000c

/-- The high byte of a subtype holds capability bits, such as the version
of the pointer authentication ABI. -/
def archOf (cpu subtype : Nat) : Option Arch :=
  match cpu, subtype % 2^24 with
  | 0x01000007, 3 => some .x64
  | 0x0100000c, 0 | 0x0100000c, 1 => some .arm64
  | 0x0100000c, 2 => some .arm64e
  | _, _ => none

/-- The next `count` commands, from `p` on. -/
def readCommands (table : ByteArray) : Nat → Nat → Array Command → Result (Array Command)
  | 0, _, found => return found
  | count+1, p, found => do
    let length ← field table (p+4) 4
    require (8 ≤ length && length % 8 == 0) s!"invalid load command size {length}"
    let code ← field table p 4
    readCommands table count (p+length) (found.push ⟨code,← slice table p length⟩)

def readHeader (b : ByteArray) : Result Header := do
  let magic ← field b 0 4
  require (magic != 0xfeedface) "32-bit Mach-O files are unsupported"
  require (magic == 0xfeedfacf) "not a Mach-O file"
  let cpu ← field b 4 4
  let subtype ← field b 8 4
  let some arch := archOf cpu subtype | throw s!"unsupported CPU type {cpu} with subtype {subtype}"
  let table ← slice b 32 (← field b 20 4)
  let commands ← readCommands table (← field b 16 4) 0 #[]
  return ⟨arch,← field b 12 4,← field b 24 4,commands⟩

def segment := 0x19
def symbolTable := 0x2
def dynamicSymbolTable := 0xb
def buildVersion := 0x32

/-- The older commands that each stand for one platform. -/
def oldPlatform : Nat → Option Nat
  | 0x24 => some 1
  | 0x25 => some 2
  | 0x2f => some 3
  | 0x30 => some 4
  | _ => none

/-- A file for both macOS and Mac Catalyst has a command for each. -/
def Header.platforms (h : Header) : Result (List Platform) := do
  let mut found := []
  for c in h.commands do
    if c.code == buildVersion then
      found := ⟨← field c.data 8 4,← field c.data 12 4,← field c.data 16 4⟩ :: found
    else if let some id := oldPlatform c.code then
      -- These commands never told simulators apart, but only they use x64.
      let id := if h.arch == .x64 && id != 1 then id+5 else id
      found := ⟨id,← field c.data 8 4,← field c.data 12 4⟩ :: found
  return found.reverse

/-- The only command with this code, if there is one. -/
def Header.only (h : Header) (code : Nat) : Result (Option Command) := do
  let found := h.commands.filter (·.code == code)
  require (found.size ≤ 1) s!"load command {code} is repeated"
  return found[0]?

/-- Zero-filled sections have no contents in the file. -/
def zeroFilled (flags : Nat) : Bool := [0x1,0xc,0x12].contains (flags % 256)

/-- The contents of the section with this header. -/
def sectionData (b head : ByteArray) (flags size : Nat) : Result ByteArray := do
  if zeroFilled flags then return .empty
  slice b (← field head 48 4) size

/-- A section without its relocations, and where those are in the file. `head` is its header. -/
def readSection (b head : ByteArray) : Result (Section × Nat × Nat) := do
  let name := shortName head 0
  let size ← field head 40 8
  let power ← field head 52 4
  require (power ≤ 31) s!"section {name} has alignment 2^{power}"
  let flags ← field head 64 4
  let data ← sectionData b head flags size
  return ({
    segment := shortName head 16, name, flags, align := 2^power
    address := ← field head 32 8, size, data, fixups := #[]
    reserved1 := ← field head 68 4, reserved2 := ← field head 72 4 },
    ← field head 56 4,← field head 60 4)

/-- The sections of all segments. -/
def Header.sections (h : Header) (b : ByteArray) : Result (Array (Section × Nat × Nat)) :=
  h.commands.foldlM (init := #[]) fun found c => do
    if c.code != segment then return found
    -- This also bounds the count, which the file can make up.
    let table ← slice c.data 72 (80*(← field c.data 64 4))
    let more ← (Array.range (table.size/80)).mapM fun i => do readSection b (← slice table (80*i) 80)
    return found++more

/-- One row of the symbol table. -/
structure Row where
  name : String
  /-- N_STAB, N_PEXT, N_TYPE and N_EXT bits. -/
  type : Nat
  sect : Nat
  desc : Nat
  value : Nat
  /-- The name that an N_INDR row refers to. -/
  other : Option String
  deriving Inhabited

def Row.stab (r : Row) : Bool := r.type &&& 0xe0 != 0
def Row.kind (r : Row) : Nat := r.type &&& 0xe
def Row.external (r : Row) : Bool := r.type &&& 1 != 0

/-- A name in the string table. Position zero is the empty name, whatever is stored there. -/
def tableName (names : ByteArray) (p : Nat) : Result String := if p == 0 then return "" else name names p names.size

/-- The name that an N_INDR row of this type refers to. -/
def otherName (names : ByteArray) (type value : Nat) : Result (Option String) :=
  if type &&& 0xee == 0xa then return some (← tableName names value) else return none

def readRow (table names : ByteArray) (p : Nat) : Result Row := do
  let type ← field table (p+4) 1
  let value ← field table (p+8) 8
  let other ← otherName names type value
  return ⟨← tableName names (← field table p 4),type,← field table (p+5) 1,← field table (p+6) 2,value,other⟩

def Header.rows (h : Header) (b : ByteArray) : Result (Array Row) := do
  let some c ← h.only symbolTable | return #[]
  let table ← slice b (← field c.data 8 4) (16*(← field c.data 12 4))
  let names ← slice b (← field c.data 16 4) (← field c.data 20 4)
  (Array.range (table.size/16)).mapM fun i => readRow table names (16*i)

/-- Whether this is a universal file. Java class files start in the same way,
but have a version where this has a small number of slices. -/
def universal (b : ByteArray) : Bool :=
  match bigEndian b 0 4, bigEndian b 4 4 with
  | .ok magic, .ok count => (magic == 0xcafebabe || magic == 0xcafebabf) && count < 43
  | _, _ => false

/-- The slices of a universal file, by CPU type and subtype. -/
def slices (b : ByteArray) : Result (Array (Nat × Nat × ByteArray)) := do
  let wide := (← bigEndian b 0 4) == 0xcafebabf
  let word := if wide then 8 else 4
  let row := if wide then 32 else 20
  let count ← bigEndian b 4 4
  (Array.range count).mapM fun i => do
    let p := 8+row*i
    let start ← bigEndian b (p+8) word
    require (8+row*count ≤ start) "universal slice overlaps the header"
    return (← bigEndian b p 4,← bigEndian b (p+4) 4,← slice b start (← bigEndian b (p+8+word) word))

/-- The slice to use for an architecture. Without an exact match, arm64 and
arm64e stand in for each other. An arm64e library serves arm64 programs, and
arm64 objects can be part of an arm64e program. The caller must reject an
arm64e object in an arm64 program, because its code signs pointers. -/
def choose (arch : Arch) (b : ByteArray) : Result ByteArray := do
  if !universal b then return b
  let all ← slices b
  let find := fun a => (all.find? fun s => archOf s.1 s.2.1 == some a).map (·.2.2)
  let second := match arch with
    | .x64 => none
    | .arm64 => find .arm64e
    | .arm64e => find .arm64
  let some found := (find arch).or second | throw s!"universal file has no {archName arch} slice"
  return found

end MachoLink.Read
