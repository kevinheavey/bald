import PeLinkMeaningCheck
import PeLinkMeaningFind

/-! Check a file that some linker has linked, given its command:

    PeLinkMeaningReplay out.exe ld.lld -m i386pep -o out.exe main.o -lkernel32

A file that cannot be checked is an error. With `--places FILE` first, it also writes what
`bald-validate-pdb` compares debug information with: for each section of an object, a line with its
address, or `-` if nothing leads to it, its size, checksum and number, and the object. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

/-- CRC-32 without its last step, which is what debug information has. Storage without contents
has -1. -/
private def checksum (b : ByteArray) : UInt32 :=
  if b.isEmpty then 0xffffffff else
  let table : Array UInt32 := (Array.range 256).map fun i => (List.range 8).foldl (init := i.toUInt32) fun (c : UInt32) _ =>
    if c &&& 1 = 1 then (c >>> 1) ^^^ 0xedb88320 else c >>> 1
  b.foldl (init := 0) fun (c : UInt32) x => (c >>> 8) ^^^ table[((c ^^^ x.toUInt32) &&& 255).toNat]!

private def places (l : Link) (im : Image) : String := Id.run do
  let mut out := ""
  for f in List.range l.resolved.files.size do
    let some o := l.object? f | continue
    -- The linker's own file, and those that stand for `/alternatename`.
    if o.path.startsWith "<" then continue
    -- An empty section, so that each object is there.
    out := out ++ s!"-\t0\t0\t0\t{o.path}\n"
    for (s,n) in o.sections.toList.zipIdx do
      -- IMAGE_SCN_LNK_INFO, _REMOVE and _MEM_DISCARDABLE.
      if s.size == 0 || s.flags &&& 0x2000a00 != 0 then continue
      let a := (im.at (.part f n)).elim "-" toString
      out := out ++ s!"{a}\t{s.size}\t{checksum s.data}\t{n+1}\t{o.path}\n"
  return out

def verify (path linker : String) (args : List String) (to : Option String) : IO Unit := do
  let name := ((System.FilePath.mk linker).fileName.getD "").toLower
  let style : Style := if name.startsWith "lld-link" || name.startsWith "link" then .microsoft else .gnu
  let searches := match style, ← IO.getEnv "LIB" with
    | .microsoft, some dirs => (dirs.splitOn ";").filter (!·.isEmpty)
    | _, _ => []
  let g ← load (m := IO) style (name == "ld" || name.endsWith "-ld") (name.startsWith "link") searches args
  let b ← IO.FS.readBinFile path
  let ⟨(v,r),_⟩ ← CoreLink.get (examine b)
  let l := g.link
  let x ← CoreLink.get (output b v r)
  let st := find l x
  match l.check x st.im (Find.describe l) with
  | .error e => throw (IO.userError (e ++ (st.conflict.map ("; " ++ ·)).getD ""))
  | .ok _ =>
    if let some to := to then IO.FS.writeFile to (places l st.im)
    let things := st.im.place.toList.map (·.1)
    let count (test : Thing → Bool) := things.countP test
    let lost := match l.rows x st.im, l.rows x st.im (strict := true) with
      | .ok a, .ok b => b.length-a.length
      | _, _ => 0
    IO.println s!"{count fun | .part .. => true | _ => false} sections, {count fun | .slot .. => true | _ => false} imports, {things.length} things, {lost} lost exception rows"

end PeLink.Meaning

private def run (to : Option String) : List String → IO UInt32
  | out :: linker :: args => do
    try PeLink.Meaning.verify out linker args to; return 0
    catch e => IO.eprintln s!"{out}: {e}"; return 1
  | _ => do IO.eprintln "usage: PeLinkMeaningReplay [--places FILE] OUTPUT LINKER ARGUMENTS..."; return 2

def main : List String → IO UInt32
  | "--places" :: to :: rest => run to rest
  | args => run none args
