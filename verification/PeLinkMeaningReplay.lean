import PeLinkClaim

/-! Check a file that some linker has linked, given its command, against what the claim about whole links asks of it:

    PeLinkMeaningReplay out.exe ld.lld -m i386pep -o out.exe main.o -lkernel32

A file that cannot be checked is an error, and so is one that is not right. For a command that the claim is not about it says `outside` and why. With `--places FILE` first, it also writes what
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
  let g ← Call.load (m := IO) ⟨linker,((← IO.getEnv "LIB").getD "").splitOn ";" |>.filter (!·.isEmpty),args⟩ true
  if let some reason := g.beyond then IO.println s!"outside: {reason}"; return
  if let some e := g.clashes then throw (IO.userError s!"no linker should link this: {e}")
  let b ← IO.FS.readBinFile path
  let ⟨(v,r),_⟩ ← CoreLink.get (examine b)
  let l := g.link
  let x ← CoreLink.get (output b v r)
  let st := find l x
  match audit (fun _ _ => st.im) l b with
  | .error e => throw (IO.userError (e ++ (st.conflict.map ("; " ++ ·)).getD ""))
  | .ok _ =>
    if let some to := to then IO.FS.writeFile to (places l st.im)
    let things := st.im.place.toList.map (·.1)
    let count (test : Thing → Bool) := things.countP test
    let lost := match l.rows x st.im, l.rows x st.im (strict := true) with
      | .ok a, .ok b => b.length-a.length
      | _, _ => 0
    let locals := (l.tables st.im).getD ".tls" []
    let left := (locals.filter fun m => !l.within locals m).length
    IO.println s!"{count fun | .part .. => true | _ => false} sections, {count fun | .slot .. => true | _ => false} imports, {things.length} things, {lost} lost exception rows, {left} left out of the template"

end PeLink.Meaning

private def run (to : Option String) : List String → IO UInt32
  | out :: linker :: args => do
    try PeLink.Meaning.verify out linker args to; return 0
    catch e => IO.eprintln s!"{out}: {e}"; return 1
  | _ => do IO.eprintln "usage: PeLinkMeaningReplay [--places FILE] OUTPUT LINKER ARGUMENTS..."; return 2

def main : List String → IO UInt32
  | "--places" :: to :: rest => run to rest
  | args => run none args
