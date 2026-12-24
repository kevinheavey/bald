import DynScriptPlan
import LinkObjects
import CoreLinkArchive
import LinkReferenceThin
import SystemLinkMachine

/-! Which files a search for a library may return. Systems with several
sets of libraries have files of one name for different machines. -/
namespace LinkReference.ScriptSource
open CoreLink (Disk)
open Relr.Dynamic LinkObjects

def target (name : String) : Option Nat :=
  match name with
  | "i386:x86-64" | "elf64-x86-64" => some 62
  | "i386:x64-32" | "elf32-x86-64" => some 0x1003e
  | "i386" | "elf32-i386" => some 3
  | "arm" | "elf32-littlearm" => some 40
  | "s390:64-bit" | "elf64-s390" => some 22
  | "m68k" | "elf32-m68k" => some 4
  | "sh" | "sh4" | "elf32-sh-linux" => some 42
  | "powerpc" | "powerpc:common" | "elf32-powerpc" => some 20
  | "sparc:v9" | "elf64-sparc" => some 43
  | "powerpc:common64" | "powerpc64" | "powerpc64le" | "elf64-powerpcle" => some 21
  | "loongarch" | "loongarch64" | "elf64-loongarch" => some 258
  | "aarch64" | "elf64-littleaarch64" => some 183
  | "riscv" | "riscv:rv64" | "elf64-littleriscv" => some 243
  | _ => none

def words (src : String) : Option Script.Words := do
  let ps ← Script.lex src.length src.toList
  return (Script.chunks ps).toList.map String.join

/-- The text of a file that is neither ELF nor an archive. -/
def scriptText (b : ByteArray) : Option String :=
  if b.isEmpty || b.size > 65536 || b.data[0]? == some 0x7f || isArchive b || Thin.magic b ||
      b.data.contains 0 then none else String.fromUTF8? b

/-- An input that is plain text is a library script, as in glibc's libc.so and libm.a. -/
def libraryScript [Disk m] (path : String) : m (Option String) := do
  return scriptText (← Disk.read path)

/-- The bytes from `p` on, if the file has so many. -/
def piece (b : ByteArray) (p n : Nat) : Option (List UInt8) :=
  if p+n ≤ b.size then some (b.extract p (p+n)).data.toList else none

/-- The start of an ELF file has to be for the machine. Files of other kinds are for the later stages to judge. -/
def objectSuits (wanted : SystemLink.Machine) (head : List UInt8) : Bool :=
  let code := [UInt8.ofNat wanted.code,UInt8.ofNat (wanted.code/256)]
  head.take 4 != [0x7f,69,76,70] || ((head.drop 4).take 2 ++ (head.drop 18).take 2) ==
    [if wanted.format.word == 8 then 2 else 1,if wanted.format.big then 2 else 1] ++
      if wanted.format.big then code.reverse else code

def digit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

/-- Digits followed only by spaces. -/
def decimal (bs : List UInt8) : Option Nat :=
  let ds := bs.takeWhile digit
  if ds.isEmpty || (bs.dropWhile digit).any (· != 32) then none
  else some (ds.foldl (fun n d => 10*n + (d.toNat-48)) 0)

def padded (name : String) : List UInt8 := name.toUTF8.data.toList ++ List.replicate (16-name.utf8ByteSize) 32

/-- The symbol index of BSD tools. -/
def symdef : List UInt8 := "__.SYMDEF".toUTF8.data.toList

/-- A symbol index or the long names, which are no members. -/
def isIndex (header : List UInt8) : Bool :=
  ["/","//","/SYM64/","/<ECSYMBOLS>/"].any (header.take 16 == padded ·) || header.take 9 == symdef

/-- Whether the name of a member stands in front of its contents. -/
def bsdName (header : List UInt8) : Bool := header.take 3 == [35,49,47]

/-- Whether the header, which ends at `start`, is of no member. None if the file ends before one can tell. -/
def skipped (b : ByteArray) (header : List UInt8) (start : Nat) : Option Bool :=
  if bsdName header then (piece b start 20).map (·.take 9 == symdef) else some (isIndex header)

/-- Where the contents of the first member start, from the header at `p` on. GNU ld reads no further. -/
def firstMember (b : ByteArray) (p : Nat) : Option Nat :=
  if _ : p+60 ≤ b.size then do
    let header ← piece b p 60
    if header.drop 58 != [96,10] then none
    if ← skipped b header (p+60) then
      let size ← decimal ((header.drop 48).take 10)
      firstMember b (p+60+size+size%2)
    else if bsdName header then return p+60+(← decimal ((header.drop 3).take 13))
    else return p+60
  else none
termination_by b.size-p

/-- The bytes that can start a word of a script. -/
def startsName (c : UInt8) : Bool :=
  (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90) || "_/.\\$~".toUTF8.data.contains c

def inName (c : UInt8) : Bool := startsName c || digit c || "-+=:,[]".toUTF8.data.contains c

def blank (c : UInt8) : Bool := c == 32 || c == 10 || c == 9 || c == 13

/-- What follows a comment, given what follows its first two bytes. -/
def afterComment : List UInt8 → List UInt8
  | 42::47::cs => cs
  | _::cs => afterComment cs
  | [] => []

theorem afterComment_le (cs : List UInt8) : (afterComment cs).length ≤ cs.length := by
  fun_induction afterComment cs <;> simp_all <;> omega

/-- How much of `OUTPUT_FORMAT (` a script has just said. -/
inductive Said where
  | nothing | command | «open»
  deriving DecidableEq

/-- Every OUTPUT_FORMAT of a script has to name a format that fits. Like GNU ld, this
compares names, so one that is unknown does not suit. The first name of a list counts, and a comma
belongs to a name without quotes. It does not matter which commands the words are in. -/
def formatsSuit (fits : List UInt8 → Bool) : Said → List UInt8 → Bool
  | _,[] => true
  | said,c::cs =>
    if blank c then formatsSuit fits said cs
    else if c == 47 && cs.head? == some 42 then formatsSuit fits said (afterComment cs.tail)
    else if c == 35 then formatsSuit fits said (cs.dropWhile (· != 10))
    else if c == 34 then match _shape : cs.dropWhile (· != 34) with
      | [] => true
      | _::rest => (said != .open || fits (cs.takeWhile (· != 34))) && formatsSuit fits .nothing rest
    else if startsName c then
      let word := (c::cs).takeWhile inName
      (said != .open || fits word) &&
        formatsSuit fits (if word == "OUTPUT_FORMAT".toUTF8.data.toList then .command else .nothing) (cs.dropWhile inName)
    else formatsSuit fits (if said == .command && c == 40 then .open else .nothing) cs
termination_by _ cs => cs.length
decreasing_by
  all_goals simp only [List.length_cons]
  · omega
  · have := afterComment_le cs.tail; simp at this; omega
  · have := (List.dropWhile_sublist (· != 10) (l := cs)).length_le; omega
  · have := (List.dropWhile_sublist (· != 34) (l := cs)).length_le; rw [_shape] at this; simp at this; omega
  · have := (List.dropWhile_sublist inName (l := cs)).length_le; omega
  · omega

/-- The names of the machine's own format. -/
def fits (wanted : SystemLink.Machine) (name : List UInt8) : Bool :=
  match String.fromUTF8? ⟨name.toArray⟩ with
  | some n => n.startsWith "elf" && target n == some wanted.key
  | none => false

/-- What the first look at a file says. -/
inductive Judged where
  | now (ok : Bool)
  /-- The first member of a thin archive is in this file, or at this position of the archive there. -/
  | file (path : String) (at_ : Option Nat)

/-- GNU ld judges an archive by its first member. One without members suits, and
so does a file that a later stage refuses. -/
def judge (wanted : SystemLink.Machine) (path : String) (b : ByteArray) : Judged :=
  let head := (b.extract 0 20).data.toList
  if head.length < 20 then .now true
  else if head.take 8 == "!<thin>\n".toUTF8.data.toList then
    match CoreLink.Archive.read b with
    | .ok (e::_) =>
      let name := CoreLink.Archive.readable e.name
      .file (if name.startsWith "/" then name else s!"{(System.FilePath.mk path).parent.getD "."}/{name}") e.inner
    | _ => .now true
  else if head.take 8 == "!<arch>\n".toUTF8.data.toList then
    .now (((firstMember b 8).bind (piece b · 20)).all (objectSuits wanted))
  else if head.take 4 == [0x7f,69,76,70] then .now (objectSuits wanted head)
  else .now (head.contains 0 || formatsSuit (fits wanted) .nothing b.data.toList)

/-- The same for the file with the first member of a thin archive. -/
def memberSuits (wanted : SystemLink.Machine) (b : ByteArray) : Option Nat → Bool
  | none => (piece b 0 20).all (objectSuits wanted)
  | some at_ => match CoreLink.Archive.read b with
    | .ok es => ((es.find? (·.offset == at_)).bind (·.data)).all fun d => (piece d 0 20).all (objectSuits wanted)
    | .error _ => true

def suits [Disk m] (wanted : SystemLink.Machine) (path : String) : m Bool := do
  match judge wanted path (← Disk.read path) with
  | .now ok => return ok
  | .file member at_ =>
    if ← Disk.present member then return memberSuits wanted (← Disk.read member) at_ else return true

end LinkReference.ScriptSource
