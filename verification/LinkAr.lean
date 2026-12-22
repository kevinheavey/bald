import LinkObjects
import DynThinIndex

/-! One GNU archive with a "/" or "/SYM64/" symbol index and optional "//" names.
Recover members by walking physical headers independently of the index.
An index entry addresses the header, not the ELF data that follows it. -/
namespace LinkObjects
open LinkResolve Relr.Elf

namespace Ar

structure Member where
  offset : Nat
  data : ByteArray
  object : Object
  name : ByteArray

def Member.label (m : Member) : ResultOf String := do
  let some name := String.fromUTF8? m.name | throw "invalid UTF-8 archive member label"
  return name

abbrev LongNames := List (Nat × ByteArray)

structure Entry where
  offset : Nat
  name : Nat
  deriving DecidableEq

/-- GNU fields are left justified and padded on the right. Never
interpret a suffix following a padding byte as another integer. -/
def decimal (b : ByteArray) (pos width : Nat) : ResultOf Nat := do
  need (pos+width ≤ b.size && width > 0 && bytes b pos != 32) "expected archive number"
  let mut n := 0
  let mut pad := false
  for i in [:width] do
    let c := bytes b (pos+i)
    if c == 32 then pad := true
    else
      need (!pad && 48 ≤ c && c ≤ 57) "invalid archive number"
      n := 10*n + c - 48
  return n

/-- The offsets usable by /<decimal> headers are starts of complete
names, not arbitrary suffixes inside the // table. GNU ar can round
the last entry to even length with an extra newline. -/
def longNames (b : ByteArray) : ResultOf LongNames := do
  let mut start := 0
  let mut names := []
  for i in [:b.size] do
    let c := bytes b i
    if c == 10 then
      if start == i && i+1 == b.size && i % 2 == 1 then
        start := i+1
        break
      need (start+2 ≤ i && bytes b (i-1) == 47) "bad archive long name"
      names := (start,b.extract start (i-1)) :: names
      start := i+1
    else
      need (c != 0) "NUL in archive name"
  need (start == b.size && !names.isEmpty) "unfinished archive name table"
  return names.reverse

inductive NameField where
  | index
  | sym64
  | table
  | member (starts : LongNames)

def nameField (b : ByteArray) (pos : Nat) (kind : NameField) : ResultOf ByteArray := do
  match kind with
  | .index =>
    need ((b.extract pos (pos+16)).data == "/               ".toUTF8.data) "expected GNU index"
    return .empty
  | .sym64 =>
    need ((b.extract pos (pos+16)).data == "/SYM64/         ".toUTF8.data) "expected GNU 64-bit index"
    return .empty
  | .table =>
    need ((b.extract pos (pos+16)).data == "//              ".toUTF8.data) "bad archive name table"
    return .empty
  | .member starts =>
    if bytes b pos == 47 then
      let off ← decimal b (pos+1) 15
      let some name := starts.lookup off | throw "bad archive name offset"
      return name
    else
      let mut slash := 0
      for i in [:16] do
        let c := bytes b (pos+i)
        if slash != 0 then need (c == 32) "bad archive name padding"
        else if c == 47 then slash := i
        else need (c != 0 && c != 10) "bad archive name"
      need (slash != 0) "unterminated archive name"
      return b.extract pos (pos+slash)

def headerAt (b : ByteArray) (pos : Nat) (kind : NameField) :
    ResultOf (ByteArray × Nat × ByteArray) := do
  need (pos + 60 ≤ b.size && bytes b (pos+58) == 96 && bytes b (pos+59) == 10)
    "bad archive header"
  let label ← nameField b pos kind
  let size ← decimal b (pos+48) 10
  let stop := pos + 60 + size
  need (size > 0 && stop ≤ b.size) "empty or truncated archive member"
  need (size % 2 == 0 || (stop < b.size && bytes b stop == 10)) "missing archive alignment byte"
  return (b.extract (pos+60) stop, stop + size % 2, label)

def indexEntry (r : Relr.Dynamic.Thin.Row) : Entry := ⟨r.1,key r.2⟩

def namesEnd (rs : List Relr.Dynamic.Thin.Row) (wide : Bool) :=
  (rs.length+1)*(if wide then 8 else 4) + (rs.map fun r => r.2.length+1).sum

/-- Archivers round the map up with NUL bytes. GNU ar uses an even
length. LLVM and rustc round to eight bytes, so an rlib with an empty
map still holds four zeros after its count. -/
def zeroTail (b : ByteArray) (pos : Nat) : Bool :=
  pos ≤ b.size && b.size - pos < 8 && (List.range (b.size-pos)).all fun i => bytes b (pos+i) == 0

/-- The static profile checks all names and permits only alignment
padding after them. The shared decoder also serves readers
that only consume the declared prefix of a map. -/
def readIndex (b : ByteArray) (wide : Bool := false) : ResultOf (List Entry) := do
  let rows ← Relr.Dynamic.Thin.decode b wide
  need (rows.all fun r => !r.2.isEmpty) "bad archive index name"
  need (zeroTail b (namesEnd rows wide)) "extra archive index data"
  return rows.map indexEntry

def mapHeader (wide : Bool) : NameField := if wide then .sym64 else .index

def indexAtStart (b : ByteArray) : ResultOf (List Entry × Nat) := do
  let wide := (b.extract 8 24).data == "/SYM64/         ".toUTF8.data
  let (table, start, _) ← headerAt b 8 (mapHeader wide)
  let index ← readIndex table wide
  return (index,start)

def published (mode : ReadMode) (o : Object) : Object :=
  match mode with
  | .certificate => o
  | .reference | .runtime | .pic | .picRuntime => { o with defs := o.defs.filter (fun d => external d.key) }

/-- Archive structure and map validation are independent of the target
object reader. The certificate and x86 profiles retain their own decoder. -/
abbrev Reader := Nat → ByteArray → ReadMode → ResultOf UnitFile

def scan (b : ByteArray) (mode : ReadMode) (names : LongNames) :
    Nat → Nat → Nat → optParam Reader (@unitFile) → ResultOf (List Member)
  | 0, _, pos, _ => do
    need (pos == b.size) "trailing archive data"
    return []
  | fuel+1, idx, pos, decode => do
    if pos == b.size then return []
    let (data, nextPos, label) ← headerAt b pos (.member names)
    let u ← decode idx data mode
    let obj := published mode u.object
    need (mode != .certificate || !obj.defs.isEmpty) "empty archive index member"
    let more ← scan b mode names fuel (idx+1) nextPos decode
    return ⟨pos,data,obj,label⟩ :: more

/-- The optional long name table precedes the physical members, whether
or not the archive has a symbol index. -/
def memberStart (b : ByteArray) (start : Nat) : ResultOf (LongNames × Nat) := do
  if bytes b start == 47 && bytes b (start+1) == 47 then
    let (data, pos, _) ← headerAt b start .table
    let names ← longNames data
    return (names,pos)
  return ([],start)

def directory (b : ByteArray) : ResultOf (List Entry × LongNames × Nat) := do
  need ((b.extract 0 8).data == "!<arch>\n".toUTF8.data) "bad archive magic"
  if b.size == 8 then return ([],[],8)
  let (index, start) ← indexAtStart b
  let (names,pos) ← memberStart b start
  return (index,names,pos)

def read (b : ByteArray) (base : Nat) (mode : ReadMode := .certificate)
    (decode : Reader := @unitFile) : ResultOf (List Entry × List Member) := do
  let (index,names,start) ← directory b
  need (mode != .certificate || !index.isEmpty) "empty archive index"
  let members ← scan b mode names ((b.size-start)/60) base start decode
  return (index, members)

def expected (ms : List Member) : List Entry :=
  ms.flatMap fun m => m.object.defs.map fun d => ⟨m.offset, d.key⟩

private theorem within_member (pool : Nat → Bool) (k off : Nat) (ds : List Defn) :
    (ds.map (fun d => Entry.mk off d.key)).find? (fun e => pool e.offset && e.name == k) =
      if pool off && ds.any (fun d => d.key == k) then some ⟨off,k⟩ else none := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    cases h : pool off <;> by_cases eq : d.key = k <;>
      simp [ih, h, eq]

theorem first_provider (ms : List Member) (pool : Nat → Bool) (k : Nat) :
    ((expected ms).find? (fun e => pool e.offset && e.name == k)).map Entry.offset =
      (ms.find? (fun m => pool m.offset && provides k m.object)).map Member.offset := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold expected at *
    rw [List.flatMap_cons, List.find?_append, within_member, List.find?_cons]
    unfold provides at *
    cases pool m.offset && m.object.defs.any (fun d => d.key == k)
    · rw [ite_eq_right (by decide)]
      exact ih
    · rfl

-- Two entries for the same member, including a final GNU padding byte.
private def sample := ByteArray.mk #[0,0,0,2, 0,0,1,2, 0,0,1,2, 97,0, 98,99,0, 0]

#guard (readIndex sample).toOption = some [⟨258,key [97]⟩, ⟨258,key [98,99]⟩]
#guard (readIndex (sample.extract 0 11)).toOption = none
#guard (readIndex (sample.extract 0 16)).toOption = none
#guard (readIndex (sample ++ ⟨Array.replicate 6 0⟩)).toOption = (readIndex sample).toOption
#guard (readIndex (sample ++ ⟨Array.replicate 7 0⟩)).toOption = none
#guard (readIndex (sample.push 1)).toOption = none
#guard (readIndex ⟨Array.replicate 8 0⟩).toOption = some []

-- Member size excludes the alignment byte. Its absence at EOF is an error.
private def shortMember := "x.o/            0           0     0     644     1         `\nx".toUTF8

#guard (headerAt (shortMember.push 10) 0 (.member [])).toOption.map (fun m => m.2.1) = some 62
#guard (headerAt shortMember 0 (.member [])).toOption.isNone
#guard (headerAt (shortMember.push 10) 0 .index).toOption.isNone

#guard (nameField shortMember 0 (.member [])).toOption.map String.fromUTF8? = some (some "x.o")
#guard ((longNames "an extended filename.o/\nnext name.o/\n".toUTF8).toOption >>= fun names =>
  (nameField "/24             ".toUTF8 0 (.member names)).toOption >>= String.fromUTF8?) = some "next name.o"

end Ar

def archiveMembers (b : ByteArray) (base : Nat := 0) (mode : ReadMode := .certificate)
    (decode : Ar.Reader := @unitFile) : ResultOf (List ByteArray) := do
  let (index, members) ← Ar.read b base mode decode
  need (decide (index = Ar.expected members)) "archive index mismatch"
  return members.map Ar.Member.data

/-- For any remaining pool of member offsets, the first index hit and the
resolver's first matching member agree, including for repeated names. -/
theorem archive_exact {decode : Ar.Reader} {mode : ReadMode} {b : ByteArray} {base : Nat} {data : List ByteArray}
    (ok : archiveMembers b base mode decode = .ok data) :
    ∃ index members, Ar.read b base mode decode = .ok (index, members) ∧
      data = members.map Ar.Member.data ∧ index = Ar.expected members ∧
      ∀ (pool : Nat → Bool) k,
        (index.find? (fun e => pool e.offset && e.name == k)).map Ar.Entry.offset =
          (members.find? (fun m => pool m.offset && provides k m.object)).map Ar.Member.offset := by
  unfold archiveMembers at ok
  cases h : Ar.read b base mode decode with
  | error e => simp [h, Bind.bind, Except.bind] at ok
  | ok pair =>
    obtain ⟨index, members⟩ := pair
    by_cases eq : index = Ar.expected members
    · subst index
      simp [h, Bind.bind, Except.bind, need, pure, Except.pure] at ok
      exact ⟨_, _, rfl, ok.symm, rfl, Ar.first_provider members⟩
    · simp [h, Bind.bind, Except.bind, need, eq] at ok

end LinkObjects
