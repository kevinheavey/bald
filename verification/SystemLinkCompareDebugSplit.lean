import SystemLinkCompareDebugFile
import SystemLinkCompareDebugHash

/-! A program and the separate file with its debug information. Together they give
the file that the linker had before it split them. All other checks, that of the
build ID too, look at this one. -/
namespace SystemLink.Debug
open LinkObjects Relr.Elf LinkEdit LinkFinish

/-- `.gnu_debuglink` names the debug file and has its checksum. -/
def File.linksTo (f : File) (name : Name) (debug : ByteArray) : Check Unit := do
  let part := "debug link"
  let some r ← f.find? ".gnu_debuglink" | wrong part "missing"
  let b := f.data r
  must (r.kind == 1 && r.flags == 0 && r.addr == 0 && r.align == 4 && r.stride == 0 && r.link == 0 && r.info == 0) part "invalid section header"
  must (b.extract 0 name.size == name && b.size > name.size) part "another name"
  let pad := 4-name.size%4
  must (b.size == name.size+pad+4 && (List.range pad).all fun i => b.get! (name.size+i) == 0) part "invalid padding"
  must (number b (name.size+pad) 4 == Hash.crc debug) part "wrong checksum of the debug file"
  must (f.rows.all fun r => !(hasPrefix r.name ".debug_" && !r.allocated || hasPrefix r.name ".zdebug_")) part
    "the program still has debug information"

private def debugOnly (r : Row) : Bool :=
  !r.allocated && (hasPrefix r.name ".debug_" || hasPrefix r.name ".zdebug_" || r.name == ascii ".shstrtab")

/-- The debug file repeats the program's headers. Its loaded sections have no
contents, apart from notes. -/
def File.mirrors (debug f : File) : Check Unit := do
  let part := "debug file"
  must (debug.kind == f.kind && debug.entry == f.entry && number debug.bytes 32 8 == number f.bytes 32 8 && debug.programs.length == f.programs.length &&
    debug.bytes.extract 0 16 == f.bytes.extract 0 16 && debug.bytes.extract 18 24 == f.bytes.extract 18 24) part "another ELF header"
  let head := number f.bytes 32 8+56*number f.bytes 56 2
  -- Notes, with their places in both files.
  let notes := (f.rows.toList.zip debug.rows.toList).filterMap fun (r,s) =>
    if r.allocated && r.kind == 7 && r.size > 0 then some (r,s.start) else none
  for (a,b) in f.programs.zip debug.programs do
    must (a.kind == b.kind && a.flags == b.flags && a.vaddr == b.vaddr && a.memsz == b.memsz && a.align == b.align) part "another segment"
    -- Far contents can move to the front by whole pages.
    must (b.offset ≤ a.offset && (a.offset-b.offset) % 4096 == 0 && (b.filesz > 0 || a.offset == b.offset)) part "a segment is elsewhere"
    let stop := a.offset+a.filesz
    let own := if a.offset < head then min stop head else a.offset
    let last := notes.foldl (init := own) fun n (r,start) =>
      if a.offset ≤ r.start && r.start+r.size ≤ stop && start+a.offset == r.start+b.offset then max n (r.start+r.size) else n
    must (b.filesz == last-a.offset) part s!"the segment at {b.vaddr} has {b.filesz} bytes"
  for h : i in [:debug.rows.size] do
    let s := debug.rows[i]
    if i == 0 then continue
    must ((debug.all (text s.name)).length == 1) part s!"several sections with the name {text s.name}"
    if debugOnly s then continue
    let some r ← f.find? (text s.name) | wrong part s!"{text s.name} is not in the program"
    let same := s.flags == r.flags && s.addr == r.addr && s.size == r.size && s.align == r.align && s.stride == r.stride && s.info == r.info
    let linked := ((debug.rows[s.link]?).map (·.name)) == ((f.rows[r.link]?).map (·.name))
    must (same && linked) part s!"{text s.name} has another header than in the program"
    if r.allocated then
      must (((f.rows[i]?).map (·.name)) == some s.name) part "another order of sections"
      if r.kind == 7 then
        must (s.kind == 7 && debug.data s == f.data r) part s!"another {if r.name == ascii idName then "build ID" else text r.name} in the mirror"
      else must (s.kind == 8) part s!"{text s.name} has contents"
    else
      must (s.kind == r.kind) part s!"{text s.name} has another type"
      must (debug.data s == f.data r) part s!"another {if s.kind == 2 || s.kind == 3 then "symbol table" else text s.name}"
  for r in f.rows.toList.drop 1 do
    must (r.name == ascii ".gnu_debuglink" || debug.rows.any (·.name == r.name)) part s!"missing {text r.name}"

private def put (b : ByteArray) (p width n : Nat) : ByteArray :=
  (List.range width).foldl (fun b i => b.set! (p+i) (n/256^i).toUInt8) b

private def grow (b : ByteArray) (n : Nat) : ByteArray := b ++ ⟨Array.replicate (n-b.size) 0⟩

/-- The file before the split: the program up to its last loaded byte, then the
other sections of the debug file and its section headers. -/
def File.rejoin (f debug : File) : ByteArray := Id.run do
  let loaded := f.rows.foldl (init := 64) fun n r => if r.allocated && r.kind != 8 then max n (r.start+r.size) else n
  let mut out := f.bytes.extract 0 loaded
  let at_ := number debug.bytes 40 8
  let mut table := debug.bytes.extract at_ (at_+64*debug.rows.size)
  for h : i in [:debug.rows.size] do
    let s := debug.rows[i]
    if i == 0 then continue
    let start ← if s.allocated then
        let r := (f.rows[i]?).getD s
        table := put table (64*i+4) 4 r.kind
        pure r.start
      else
        out := grow out (CoreLink.Layout.alignUp out.size (max 1 s.align))
        let start := out.size
        out := out ++ debug.data s
        pure start
    table := put table (64*i+24) 8 start
  out := grow out (CoreLink.Layout.alignUp out.size 8)
  out := put out 40 8 out.size
  out := put out 60 2 (number debug.bytes 60 2)
  out := put out 62 2 (number debug.bytes 62 2)
  return out ++ table

/-- A copy of the program from which a tool removed what does not run. -/
def File.stripped (f package : File) (name : Name) (debug : Option ByteArray) : Check Unit := do
  let part := "stripped file"
  if let some d := debug then package.linksTo name d
  -- Tools cut a segment off where its last section ends.
  let holds := fun (a b : Program) => a.memsz == b.memsz || b.memsz < a.memsz && b.filesz ≤ b.memsz && f.rows.all fun r =>
    !r.allocated || r.tls && r.kind == 8 || r.addr < a.vaddr || a.vaddr+a.memsz ≤ r.addr || r.addr+r.size ≤ a.vaddr+b.memsz
  must (package.kind == f.kind && package.entry == f.entry && package.programs.length == f.programs.length &&
    (f.programs.zip package.programs).all fun (a,b) => a.kind == b.kind && a.flags == b.flags && a.vaddr == b.vaddr && a.filesz == b.filesz && holds a b)
    part "another ELF header or segment"
  for r in f.rows do
    if !r.allocated then continue
    let some s ← package.find? (text r.name) | wrong part s!"missing {text r.name}"
    must (s.addr == r.addr && s.size == r.size && s.kind == r.kind && package.data s == f.data r) part s!"another {text r.name}"

end SystemLink.Debug
