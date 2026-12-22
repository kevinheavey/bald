import LinkReferenceBsd

/-! GNU thin archives retain physical index offsets and member order, but
the payloads come from a snapshot of external files. Only the index and
the long-name table occupy space after their 60-byte headers. -/
namespace LinkReference
open LinkObjects Relr.Elf

def isArchive (b : ByteArray) : Bool := (b.extract 0 8).data == "!<arch>\n".toUTF8.data

def Whole.hasIndex (b : ByteArray) : Bool :=
  let name := (b.extract 8 24).data
  name == "/               ".toUTF8.data || name == "/SYM64/         ".toUTF8.data

namespace Thin

abbrev Files := List (String × ByteArray)

def magic (b : ByteArray) := (b.extract 0 8).data == "!<thin>\n".toUTF8.data

structure Header where
  path : String
  origin : Option Nat

/-- GNU ar uses /offset for a path and /offset:origin for an object
inside a regular archive. The recorded size may be stale after a rebuild.
It controls neither the next header nor the length of the external file. -/
def header (b : ByteArray) (names : Ar.LongNames) (pos : Nat) : ResultOf Header := do
  need (pos+60 ≤ b.size && bytes b pos == 47 && bytes b (pos+58) == 96 &&
    bytes b (pos+59) == 10) "bad thin archive header"
  let _ ← Ar.decimal b (pos+48) 10
  let colon := (List.range 16).find? fun i => bytes b (pos+i) == 58
  -- GNU ar may leave the original slash terminator in column 16
  -- when replacing a 15-byte name with a long-name table offset.
  let endField := if bytes b (pos+15) == 47 then 15 else 16
  let endName := colon.getD endField
  let off ← Ar.decimal b (pos+1) (endName-1)
  let some raw := names.lookup off | throw "bad thin archive name offset"
  let some path := String.fromUTF8? raw | throw "invalid UTF-8 thin archive path"
  let origin ← match colon with
    | none => pure none
    | some i => do
      need (bytes b (pos+i-1) != 32) "padded thin archive name offset"
      some <$> Ar.decimal b (pos+i+1) (endField-i-1)
  return ⟨path,origin⟩

structure Directory where
  index : Option (List Ar.Entry)
  names : Ar.LongNames
  start : Nat

def directory (b : ByteArray) (whole : Bool) : ResultOf Directory := do
  need (magic b) "bad thin archive magic"
  if Whole.hasIndex b then
    let (index,next) ← Ar.indexAtStart b
    let (names,start) ← Ar.memberStart b next
    return ⟨some index,names,start⟩
  need (whole || b.size == 8) "missing thin archive index"
  let (names,start) ← Ar.memberStart b 8
  return ⟨none,names,start⟩

def positions (b : ByteArray) (d : Directory) : ResultOf (List Nat) := do
  need (d.start ≤ b.size && (b.size-d.start)%60 == 0) "trailing thin archive data"
  return (List.range ((b.size-d.start)/60)).map fun i => d.start + i*60

/-- Open only paths referenced by headers. Multiple origins in one
external archive use the same snapshot. -/
def paths (b : ByteArray) (whole : Bool) : ResultOf (List String) := do
  let d ← directory b whole
  let ps ← positions b d
  let hs ← ps.mapM (header b d.names)
  return (hs.map Header.path).eraseDups

/-- Walk the ordinary archive from its first member. An offset into a
payload, even if it resembles a header, is not a nested member. -/
def nested (b : ByteArray) (names : Ar.LongNames) (origin : Nat) :
    Nat → Nat → ResultOf ByteArray
  | 0, _ => throw "missing nested archive member"
  | fuel+1, pos => do
    need (pos ≤ origin) "bad nested archive origin"
    let (data,next,_) ← Ar.headerAt b pos (.member names)
    if pos == origin then return data
    nested b names origin fuel next

def firstMember (b : ByteArray) : ResultOf Nat :=
  if Whole.hasIndex b then Prod.snd <$> Ar.indexAtStart b else pure 8

def fetch (fs : Files) (h : Header) : ResultOf ByteArray := do
  let some b := fs.lookup h.path | throw "missing thin archive member"
  let some pos := h.origin | return b
  need (isArchive b) "expected regular nested archive"
  let first ← firstMember b
  let (names,start) ← Ar.memberStart b first
  nested b names pos ((b.size-start)/60) start

def member (decode : Ar.Reader) (mode : ReadMode) (b : ByteArray) (fs : Files) (d : Directory) (base : Nat) (pos : Nat) :
    ResultOf Ar.Member := do
  let h ← header b d.names pos
  let data ← fetch fs h
  let u ← decode (base+(pos-d.start)/60) data mode
  return ⟨pos,data,Ar.published mode u.object,h.path.toUTF8⟩

def indexedMembers (b : ByteArray) (fs : Files) (base : Nat) (whole : Bool)
    (mode : ReadMode) (decode : Ar.Reader := @unitFile) :
    ResultOf (List Ar.Member) := do
  let d ← directory b whole
  let ps ← positions b d
  let ms ← ps.mapM (member decode mode b fs d base)
  need (d.index.all fun es => decide (es = Ar.expected ms)) "thin archive index mismatch"
  return ms

def members (b : ByteArray) (fs : Files) (base : Nat) (whole : Bool)
    (mode : ReadMode) (decode : Ar.Reader := @unitFile) :
    ResultOf (List ByteArray) := do
  return (← indexedMembers b fs base whole mode decode).map Ar.Member.data

end Thin

inductive Archive where
  | regular (b : ByteArray)
  | bsd (b : ByteArray)
  | thin (b : ByteArray) (fs : Thin.Files)

def Archive.lazyMembers (a : Archive) (base : Nat) (mode : ReadMode := .reference)
    (decode : Ar.Reader := indexUnit) : ResultOf (List ByteArray) :=
  match a with
  | .regular b => archiveMembers b base mode decode
  | .bsd b => Bsd.members b base false mode decode
  | .thin b fs => Thin.members b fs base false mode decode

end LinkReference
