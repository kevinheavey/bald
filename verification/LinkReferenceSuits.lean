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

/-- An ELF file has to be for the machine. Files of other kinds are for the later stages to judge. -/
def objectSuits (wanted : SystemLink.Machine) (b : ByteArray) : Bool :=
  b.size < 20 || Relr.Elf.number b 0 4 != 0x464c457f || SystemLink.Machine.ofFile b == some wanted

/-- Every OUTPUT_FORMAT of the script has to name the format of the machine. Like GNU ld, this
compares names, so one that is unknown does not suit. The first name of a list counts, but
GNU ld takes a list without quotes for one long name. -/
def formatsSuit (wanted : SystemLink.Machine) : Script.Words → Bool
  | "OUTPUT_FORMAT"::"("::name::after::rest =>
    let plain := Script.unquote name
    plain.startsWith "elf" && target plain == some wanted.key && (after == ")" || plain != name) && formatsSuit wanted rest
  | _::rest => formatsSuit wanted rest
  | [] => true

/-- What the first look at a file says. -/
inductive Judged where
  | now (ok : Bool)
  /-- The first member of a thin archive is in this file, or at this position of the archive there. -/
  | file (path : String) (at_ : Option Nat)

/-- GNU ld judges an archive by its first member. One without members suits, and
so does a file that a later stage refuses. -/
def judge (wanted : SystemLink.Machine) (path : String) (b : ByteArray) : Judged :=
  if CoreLink.Archive.recognizes b then
    match CoreLink.Archive.read b with
    | .ok (e::_) => match e.data with
      | some data => .now (objectSuits wanted data)
      | none =>
        let name := CoreLink.Archive.readable e.name
        .file (if name.startsWith "/" then name else s!"{(System.FilePath.mk path).parent.getD "."}/{name}") e.inner
    | _ => .now true
  else match scriptText b with
    | some text => .now ((words text).all (formatsSuit wanted))
    | none => .now (objectSuits wanted b)

/-- The same for the file with the first member of a thin archive. -/
def memberSuits (wanted : SystemLink.Machine) (b : ByteArray) : Option Nat → Bool
  | none => objectSuits wanted b
  | some at_ => match CoreLink.Archive.read b with
    | .ok es => ((es.find? (·.offset == at_)).bind (·.data)).all (objectSuits wanted)
    | .error _ => true

def suits [Disk m] (wanted : SystemLink.Machine) (path : String) : m Bool := do
  match judge wanted path (← Disk.read path) with
  | .now ok => return ok
  | .file member at_ =>
    if ← Disk.present member then return memberSuits wanted (← Disk.read member) at_ else return true

end LinkReference.ScriptSource
