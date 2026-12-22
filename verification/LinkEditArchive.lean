import LinkEdit
import LinkReferenceThin

/-! Replace members of a static archive before the ordinary link reads it.
The result is a regular GNU archive with the same member order, names and
index entries. An archive whose index disagrees with its members is left
alone, so the archive reader still reports the problem. -/
namespace LinkEdit.Archives
open LinkObjects LinkReference Relr.Elf Relr.Elf.Objects

structure Member where
  offset : Nat
  label : ByteArray
  data : ByteArray

abbrev Index := Option (List Ar.Entry)

def regular (b : ByteArray) : ResultOf (Index × Array Member) := do
  if b.size == 8 then return (some [],#[])
  let (index,start) ← if Whole.hasIndex b then (fun (i,n) => (some i,n)) <$> Ar.indexAtStart b else pure (none,8)
  let (names,start) ← Ar.memberStart b start
  let mut pos := start
  let mut out := #[]
  for _ in [:(b.size-start)/60+1] do
    if pos ≥ b.size then break
    let (data,next,label) ← Ar.headerAt b pos (.member names)
    out := out.push ⟨pos,label,data⟩
    pos := next
  need (pos == b.size) "trailing archive data"
  return (index,out)

def read : LinkReference.Archive → ResultOf (Index × Array Member)
  | .regular b => regular b
  | .bsd b => do
    let d ← Bsd.directory b true
    let rows ← Bsd.rows b d
    return (d.entries,(rows.map fun h => ⟨h.offset,h.label,h.data⟩).toArray)
  | .thin b fs => do
    let d ← Thin.directory b true
    let rows ← (← Thin.positions b d).mapM fun pos => do
      let h ← Thin.header b d.names pos
      pure (Member.mk pos h.path.toUTF8 (← Thin.fetch fs h))
    return (d.index,rows.toArray)

/-- The names which the index lists for each member, in symbol order. -/
def indexed (es : List Ar.Entry) (ms : Array Member) : ResultOf (Option (Array (Array Name))) := do
  let mut listed : Std.HashSet (Nat × Nat) := {}
  for e in es do listed := listed.insert (e.offset,e.name)
  let mut total := 0
  let mut out := #[]
  for m in ms do
    let mut names := #[]
    if m.data.size ≥ 64 && number m.data 0 4 == 0x464c457f then
      let f ← readInfoAs 8 1 m.data
      for s in f.symbols do
        if s.binding != 0 && s.sect != 0 && listed.contains (m.offset,key s.name) then
          names := names.push (ByteArray.mk (s.name.map Nat.toUInt8).toArray)
    total := total+names.size
    out := out.push names
  return if total == es.length then some out else none

def spaces (n : Nat) (s : ByteArray) : ByteArray := s ++ ⟨Array.replicate (n-s.size) 32⟩

def header (name : ByteArray) (size : Nat) : ByteArray :=
  spaces 16 name ++ spaces 12 "0".toUTF8 ++ spaces 6 "0".toUTF8 ++ spaces 6 "0".toUTF8 ++
    spaces 8 "644".toUTF8 ++ spaces 10 (toString size).toUTF8 ++ "`\n".toUTF8

def big (n v : Nat) : ByteArray := ⟨(Array.range n).map fun i => (v/256^(n-1-i)).toUInt8⟩

def even (b : ByteArray) (c : UInt8) : ByteArray := if b.size%2 == 0 then b else b.push c

def write (names : Option (Array (Array Name))) (ms : Array (ByteArray × ByteArray)) : ResultOf ByteArray := do
  let mut long := ByteArray.empty
  let mut heads := #[]
  for (label,data) in ms do
    need (!label.isEmpty && label.data.all fun c => c != 0 && c != 10) "bad archive member name"
    if label.size ≤ 15 && !label.data.contains 47 && !label.data.contains 32 then
      heads := heads.push (header (label.push 47) data.size)
    else
      heads := heads.push (header s!"/{long.size}".toUTF8 data.size)
      long := long ++ label ++ "/\n".toUTF8
  long := even long 10
  let table := if long.isEmpty then .empty else header "//".toUTF8 long.size ++ long
  let strings := names.map fun ns => ns.foldl (init := ByteArray.empty) fun b row =>
    row.foldl (fun b n => (b ++ n).push 0) b
  let count := (names.getD #[]).foldl (fun n row => n+row.size) 0
  let mapSize := (strings.map fun s => 4+4*count+s.size+s.size%2).getD 0
  let start := 8+(if names.isSome then 60+mapSize else 0)+table.size
  let mut body := ByteArray.empty
  let mut offsets := #[]
  for (head,(_,data)) in heads.zip ms do
    offsets := offsets.push (start+body.size)
    body := even (body ++ head ++ data) 10
  need (start+body.size < 2^32) "archive too large to edit"
  let mut out := "!<arch>\n".toUTF8
  if let (some ns,some strings) := (names,strings) then
    out := out ++ header "/".toUTF8 mapSize ++ big 4 count
    for (row,pos) in ns.zip offsets do
      for _ in row do out := out ++ big 4 pos
    out := even (out ++ strings) 0
  return out ++ table ++ body

/-- The archive that a run of objects between `--start-lib` and `--end-lib` stands for. -/
def collect (members : List (String × ByteArray)) : ResultOf ByteArray := do
  let mut names := #[]
  for (path,b) in members do
    let f ← (readInfoAs 8 1 b).mapError fun e => s!"{path}: {e}"
    names := names.push ((f.symbols.filter fun s => s.binding != 0 && s.sect != 0 && !s.name.isEmpty).map
      fun s => ByteArray.mk (s.name.map Nat.toUInt8).toArray)
  write (some names) (members.map fun (path,b) => (path.toUTF8,b)).toArray

/-- `change` returns nothing for a member that stays as it is. -/
def edit [Monad m] [MonadExceptOf String m] (a : LinkReference.Archive)
    (change : String → ByteArray → m (Option ByteArray)) : m LinkReference.Archive := do
  let .ok (index,ms) := read a | return a
  let mut rows := #[]
  let mut changed := false
  for x in ms do
    match ← change ((String.fromUTF8? x.label).getD "member") x.data with
    | none => rows := rows.push (x.label,x.data)
    | some b =>
      rows := rows.push (x.label,b)
      changed := true
  if !changed then return a
  let names ← match index with
    | none => pure none
    | some es =>
      let .ok (some names) := indexed es ms | return a
      pure (some names)
  match write names rows with
  | .ok b => return .regular b
  | .error e => throw e

end LinkEdit.Archives
