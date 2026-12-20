import LinkObjects

/-! One GNU archive with a 32-bit "/" symbol index and short names.
Recover members by walking physical headers independently of the index.
An index entry addresses the header, not the ELF data that follows it. -/
namespace LinkObjects
open LinkResolve Relr.Elf

namespace Ar

structure Member where
  offset : Nat
  data : ByteArray
  object : Object

structure Entry where
  offset : Nat
  name : Nat
  deriving DecidableEq

private def headerAt (b : ByteArray) (pos : Nat) (isIndex : Bool) :
    ResultOf (ByteArray × Nat) := do
  need (pos + 60 ≤ b.size && bytes b (pos+58) == 96 && bytes b (pos+59) == 10)
    "bad archive header"
  let mut slash := false
  for i in [:16] do
    let c := bytes b (pos+i)
    if slash then
      need (c == 32) "bad archive name padding"
    else if c == 47 then
      need ((i == 0) == isIndex) "expected GNU index then short archive names"
      slash := true
    else
      need (32 < c && c < 127) "unsupported archive name"
  need slash "unterminated archive name"
  let mut size := 0
  let mut pad := false
  for i in [:10] do
    let c := bytes b (pos+48+i)
    if c == 32 then
      pad := true
    else
      need (!pad && 48 ≤ c && c ≤ 57) "invalid archive member size"
      size := 10*size + c - 48
  let stop := pos + 60 + size
  need (size > 0 && stop ≤ b.size) "empty or truncated archive member"
  need (size % 2 == 0 || bytes b stop == 10) "missing archive alignment byte"
  return (b.extract (pos+60) stop, stop + size % 2)

private def big32 (b : ByteArray) (i : Nat) : Nat :=
  ((bytes b i * 256 + bytes b (i+1)) * 256 + bytes b (i+2)) * 256 + bytes b (i+3)

private def readIndex (b : ByteArray) : ResultOf (List Entry) := do
  let count := big32 b 0
  let mut pos := 4 + 4*count
  need (count > 0 && pos ≤ b.size) "empty or truncated archive index"
  let mut entries := []
  for i in [:count] do
    -- Same bound on NUL-terminated names as the ET_REL reader.
    let mut name := []
    for j in [pos:min (pos+128) b.size] do
      if bytes b j == 0 then break
      name := bytes b j :: name
    pos := pos + name.length
    need (!name.isEmpty && name.length < 128 && pos < b.size && bytes b pos == 0)
      "bad archive index name"
    entries := Entry.mk (big32 b (4+4*i)) (key name.reverse) :: entries
    pos := pos + 1
  -- GNU ar can include a final NUL to round the table to an even size.
  need (pos == b.size || (pos % 2 == 1 && pos+1 == b.size && bytes b pos == 0))
    "extra archive index data"
  return entries.reverse

def read (b : ByteArray) (base : Nat) (mode : ReadMode := .certificate) : ResultOf (List Entry × List Member) := do
  need ((b.extract 0 8).data == "!<arch>\n".toUTF8.data) "bad archive magic"
  let (table, start) ← headerAt b 8 true
  let index ← readIndex table
  let mut pos := start
  let mut members := []
  for j in [:(b.size-start)/60] do
    if pos == b.size then break
    let (data, nextPos) ← headerAt b pos false
    let u ← unitFile (base+j) data mode
    let published := match mode with
      | .certificate => u.object
      | .reference => { u.object with defs := u.object.defs.filter (·.key < firstLocal) }
    need (!published.defs.isEmpty) "empty archive index member"
    members := Member.mk pos data published :: members
    pos := nextPos
  need (pos == b.size) "trailing archive data"
  return (index, members.reverse)

def expected (ms : List Member) : List Entry :=
  ms.bind fun m => m.object.defs.map fun d => ⟨m.offset, d.key⟩

private theorem within_member (pool : Nat → Bool) (k off : Nat) (ds : List Defn) :
    (ds.map (fun d => Entry.mk off d.key)).find? (fun e => pool e.offset && e.name == k) =
      if pool off && ds.any (fun d => d.key == k) then some ⟨off,k⟩ else none := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    cases h : pool off <;> by_cases eq : d.key = k <;>
      simp [List.find?_cons, ih, h, eq]

theorem first_provider (ms : List Member) (pool : Nat → Bool) (k : Nat) :
    ((expected ms).find? (fun e => pool e.offset && e.name == k)).map Entry.offset =
      (ms.find? (fun m => pool m.offset && provides k m.object)).map Member.offset := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold expected at *
    rw [List.bind_cons, List.find?_append, within_member, List.find?_cons]
    unfold provides at *
    cases pool m.offset && m.object.defs.any (fun d => d.key == k)
    · rw [if_neg (by decide)]
      exact ih
    · rfl

-- Two entries for the same member, including a final GNU padding byte.
private def sample := ByteArray.mk #[0,0,0,2, 0,0,1,2, 0,0,1,2, 97,0, 98,99,0, 0]

#guard (readIndex sample).toOption = some [⟨258,key [97]⟩, ⟨258,key [98,99]⟩]
#guard (readIndex (sample.extract 0 11)).toOption = none
#guard (readIndex (sample.extract 0 16)).toOption = none
#guard (readIndex (sample.push 0)).toOption = none

-- Member size excludes the alignment byte. Its absence at EOF is an error.
private def shortMember := "x.o/            0           0     0     644     1         `\nx".toUTF8

#guard (headerAt (shortMember.push 10) 0 false).toOption.map Prod.snd = some 62
#guard (headerAt shortMember 0 false).toOption.isNone
#guard (headerAt (shortMember.push 10) 0 true).toOption.isNone

end Ar

def archiveMembers (b : ByteArray) (base : Nat := 0) (mode : ReadMode := .certificate) : ResultOf (List ByteArray) := do
  let (index, members) ← Ar.read b base mode
  need (decide (index = Ar.expected members)) "archive index mismatch"
  return members.map Ar.Member.data

/-- For any remaining pool of member offsets, the first index hit and the
resolver's first matching member agree, including for repeated names. -/
theorem archive_exact {mode : ReadMode} {b : ByteArray} {base : Nat} {data : List ByteArray}
    (ok : archiveMembers b base mode = .ok data) :
    ∃ index members, Ar.read b base mode = .ok (index, members) ∧
      data = members.map Ar.Member.data ∧ index = Ar.expected members ∧
      ∀ (pool : Nat → Bool) k,
        (index.find? (fun e => pool e.offset && e.name == k)).map Ar.Entry.offset =
          (members.find? (fun m => pool m.offset && provides k m.object)).map Ar.Member.offset := by
  unfold archiveMembers at ok
  cases h : Ar.read b base mode with
  | error e => simp [h, Bind.bind, Except.bind] at ok
  | ok pair =>
    obtain ⟨index, members⟩ := pair
    by_cases eq : index = Ar.expected members
    · subst index
      simp [h, Bind.bind, Except.bind, need, pure, Except.pure] at ok
      exact ⟨_, _, rfl, ok.symm, rfl, Ar.first_provider members⟩
    · simp [h, Bind.bind, Except.bind, need, eq] at ok

end LinkObjects
