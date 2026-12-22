import SystemLinkImage

/-! Write the file described by an image. -/
namespace SystemLink
open Std
open CoreLink.Patch (put)

namespace Image
variable (x : Image)

/-- Displacement from the end of a four-byte operand. -/
private def next (target field : Nat) : ByteArray :=
  le 4 (((target : Int) - (field+4)) % 2^32).toNat

/-- The first entry passes the module and the relocation index to the loader. -/
private def lazyStubs : ByteArray := Id.run do
  let start := x.layout.addr ".plt"
  let mut out := join [⟨#[0xff,0x35]⟩,next (x.table+8) (start+2),⟨#[0xff,0x25]⟩,next (x.table+16) (start+8),
    ⟨#[0x0f,0x1f,0x40,0x00]⟩]
  for i in [:x.plan.calls.size] do
    out := out ++ join [⟨#[0xf3,0x0f,0x1e,0xfa,0x68]⟩,le 4 i,⟨#[0xe9]⟩,next start (x.lazyStub i+10),⟨#[0x66,0x90]⟩]
  return out

/-- endbr64, then a jump through the slot. -/
private def stubs : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [:x.plan.calls.size+x.plan.resolvers.size] do
    out := out ++ join [⟨#[0xf3,0x0f,0x1e,0xfa,0xff,0x25]⟩,next (x.jumpSlot i) (x.stub i+6),
      ⟨#[0x66,0x0f,0x1f,0x44,0x00,0x00]⟩]
  return out

private def modulo (v : Int) : Nat := (v % 2^64).toNat

private def got : ByteArray :=
  join (x.plan.slots.toList.flatMap fun (s,k,n) => (x.plan.entry s k n).1.map fun a => le 8 (modulo (x.amount a)))

/-- Until a function is bound, its slot leads back to the loader. -/
private def slots : ByteArray :=
  join ([le 8 (x.layout.addr ".dynamic"),le 8 0,le 8 0] ++
    (List.range x.plan.calls.size).map (fun i => le 8 (x.lazyStub i)) ++
    x.plan.resolvers.toList.map fun k => le 8 (x.defined k))

/-- The number of the section header holding an address of this row. -/
private def header (r : Row) : Nat :=
  if !r.defined then 0 else
    let within := fun (a : Nat) => (x.layout.sections.findIdx? fun s => s.addr ≤ a && a < s.addr+s.size)
    let find := fun (name : String) => (x.layout.at_[name]?).getD 0 + 1
    match r.source with
    | .none => 0
    | .copy n => find (if (x.copyOffsets[n]!).1 then ".dynrelro" else ".dynbss")
    | .key k =>
      match x.plan.place k with
      | .absolute _ | .layout false => 0xfff1
      | .inside f n _ =>
        let owner := x.layout.sections.findIdx? fun s => s.pieces.any fun (a,_) =>
          let atom := x.plan.atoms[a]!
          atom.file == f && atom.data.index == n
        (owner.or (within (x.value r))).elim 0xfff1 (·+1)
      -- A label can be the end of the last section.
      | .layout true => (within (x.value r)).getD (x.layout.sections.size-1) + 1
      | _ => 0xfff1

private def symbols : ByteArray :=
  join (x.tables.rows.toList.map fun r =>
    join [le 4 ((x.tables.stringAt[r.name]?).getD 0),le 1 (r.binding*16+r.kind),le 1 r.visibility,
      le 2 (x.header r),le 8 (x.value r),le 8 r.size])

private def rela (es : Array Entry) : ByteArray :=
  join (es.toList.map fun e => join [le 8 e.site,le 4 e.code,le 4 e.row,le 8 e.addend])

private def property : ByteArray :=
  join [le 4 4,le 4 16,le 4 5,plain "GNU",le 1 0,le 4 0xc0000002,le 4 4,le 4 (features x.plan),le 4 0]

/-- Contents of the sections made by the linker. -/
def syntheticData (name : String) : Option ByteArray :=
  match name with
  | ".interp" => x.plan.options.interp.map fun s => s.toUTF8.push 0
  | ".note.gnu.property" => some x.property
  | ".note.gnu.build-id" => x.plan.options.buildId.map fun n =>
    join [le 4 4,le 4 n,le 4 3,plain "GNU",le 1 0,le (alignUp n 4) 0]
  | ".gnu.hash" => some x.tables.gnu
  | ".hash" => some x.tables.sysv
  | ".dynsym" => some x.symbols
  | ".dynstr" => some x.tables.strings
  | ".gnu.version" => some x.tables.versions
  | ".gnu.version_d" => some x.tables.defs
  | ".gnu.version_r" => some x.tables.needs
  | ".rela.dyn" => some (rela x.explicit)
  | ".relr.dyn" =>
    let words := x.compact
    some (join (words.map (le 8) ++ List.replicate (x.layout.size name/8-words.length) (le 8 1)))
  | ".rela.plt" => some (rela x.jumps)
  | ".plt" => some x.lazyStubs
  | ".plt.sec" => some x.stubs
  | ".dynamic" => some (join (x.dynamic.map fun (t,v) => le 8 t ++ le 8 v))
  | ".got" => some x.got
  | ".got.plt" => some x.slots
  -- The records are written once their code addresses are known.
  | ".eh_frame_hdr" => some ⟨Array.replicate (x.layout.size name) 0⟩
  -- Storage for copies is empty, and the unwinder stops at a zero word.
  | ".dynbss" | ".dynrelro" | ".eh_frame.end" => some ⟨Array.replicate (x.layout.size name) 0⟩
  | _ => none

/-- An input relocation with its field and value. -/
structure Field where
  atom : Nat
  reloc : Reloc
  rule : Rule
  addr : Nat
  value : Int

def fieldOf (atom : Nat) (r : Reloc) (rule : Rule) : Field :=
  let a := x.plan.atoms[atom]!
  let p := x.layout.atoms[atom]! + r.offset
  ⟨atom,r,rule,p,reduce rule.fit (rule.value.compute (x.meaning (x.plan.link.key a.file r.symbol)) r.addend p)⟩

/-- Every field that input relocations write, in input order. -/
def fields : Array Field := Id.run do
  let mut out := #[]
  for i in [:x.plan.atoms.size] do
    for r in x.plan.atoms[i]!.data.relocs do
      if let some rule := rule r.code then out := out.push (x.fieldOf i r rule)
  return out

private def segmentTable : ByteArray :=
  join (x.layout.segments.toList.map fun s =>
    join [le 4 s.kind,le 4 s.flags,le 8 s.offset,le 8 s.addr,le 8 s.load,le 8 s.filesz,le 8 s.memsz,le 8 s.align])

private def link (name : String) : Nat × Nat :=
  let find := fun (n : String) => ((x.layout.at_[n]?).map (·+1)).getD 0
  match name with
  | ".dynsym" => (find ".dynstr",1)
  | ".gnu.hash" | ".hash" | ".gnu.version" | ".rela.dyn" => (find ".dynsym",0)
  | ".gnu.version_d" => (find ".dynstr",x.tables.defCount)
  | ".gnu.version_r" => (find ".dynstr",x.tables.needCount)
  | ".dynamic" => (find ".dynstr",0)
  | ".rela.plt" => (find ".dynsym",find ".got.plt")
  | _ => (0,0)

/-- Section names and headers follow the loaded part of the file. -/
private def directory : ByteArray × Nat := Id.run do
  let mut names := le 1 0
  let mut rows := [le 64 0]
  for s in x.layout.sections do
    let (link,info) := x.link s.name
    let flags := if s.name == ".rela.plt" then s.flags ||| 0x40 else s.flags
    rows := join [le 4 names.size,le 4 s.kind,le 8 flags,le 8 s.addr,le 8 s.offset,
      le 8 s.size,le 4 link,le 4 info,le 8 s.align,le 8 s.stride] :: rows
    names := (names ++ plain s.name).push 0
  let at_ := x.layout.fileEnd
  rows := join [le 4 names.size,le 4 3,le 8 0,le 8 0,le 8 at_,le 8 (names.size+10),le 4 0,le 4 0,le 8 1,le 8 0] :: rows
  names := (names ++ plain ".shstrtab").push 0
  let pad := alignUp (at_+names.size) 8 - (at_+names.size)
  return (names ++ join (List.replicate pad (le 1 0)) ++ join rows.reverse,at_+names.size+pad)

private def fileHeader (sections : Nat) : ByteArray :=
  let n := x.layout.sections.size+2
  -- Unique symbols and indirect functions are GNU extensions.
  let gnu := x.tables.rows.any fun r => r.binding == 10 || r.kind == 10
  join [⟨#[0x7f,0x45,0x4c,0x46,2,1,1,if gnu || !x.plan.resolvers.isEmpty then 3 else 0]⟩,le 8 0,
    le 2 (if x.plan.options.kind == .exec then 2 else 3),le 2 62,le 4 1,le 8 x.entryPoint,le 8 64,le 8 sections,
    le 4 0,le 2 64,le 2 56,le 2 x.layout.segments.size,le 2 64,le 2 n,le 2 (n-1)]

/-- Lay out the copied input bytes, then apply every relocation. -/
private def body : Result ByteArray := do
  let l := x.layout
  let mut b : ByteArray := ⟨Array.replicate l.fileEnd 0⟩
  for s in l.sections do
    if s.zero then continue
    if s.flags &&& 4 != 0 && !s.pieces.isEmpty then
      -- Execution can run through a gap, as between parts of .init.
      b ← put b s.offset ⟨Array.replicate s.size 0x90⟩
    for (name,off,size) in s.made do
      let some data := x.syntheticData name | throw s!"missing contents of {name}"
      require (data.size == size) s!"wrong size of {name}"
      b ← put b (s.offset+off) data
    for (off,data) in s.data do b ← put b (s.offset+off) data
    for (a,off) in s.pieces do
      let c := x.plan.atoms[a]!.data
      let data := if c.zero then ⟨Array.replicate c.size 0⟩ else c.data
      b ← put b (s.offset+off) data
  for f in x.fields do
    require (f.rule.fit.holds f.rule.width f.value) <|
      let a := x.plan.atoms[f.atom]!
      s!"{x.plan.link.source.files[a.file]!.path}: relocation type {f.reloc.code} against " ++
        s!"{x.plan.label (x.plan.link.key a.file f.reloc.symbol)} is out of range"
    b ← put b (l.offsets[f.atom]!+f.reloc.offset) (le f.rule.width (f.rule.word f.value))
  return b

/-- The search table is sorted by code address. Offsets are relative to
it. A search takes the last of several rows for one address, so records
of empty functions come first. -/
def frameHeader (b : ByteArray) : Result ByteArray := do
  let l := x.layout
  require (l.has ".eh_frame") "missing .eh_frame"
  let at_ := l.addr ".eh_frame"
  let start := l.addr ".eh_frame_hdr"
  let rows ← Frames.index b (l.offset ".eh_frame") at_ (l.size ".eh_frame")
  let rows := rows.toList.mergeSort fun a b =>
    decide (a.code < b.code || a.code == b.code && (a.size == 0 || b.size != 0))
  let rel := fun (a base : Nat) => le 4 (((a : Int)-base) % 2^32).toNat
  require (rows.all fun r => CoreLink.Patch.Fit.signed.holds 4 ((r.code : Int)-start)) "code is too far from .eh_frame_hdr"
  return join ([⟨#[1,0x1b,0x03,0x3b]⟩,rel at_ (start+4),le 4 rows.length] ++
    rows.map fun r => rel r.code start ++ rel r.record start)

/-- The loaded part with its section headers. The build ID is still zero. -/
def write : Result ByteArray := do
  let l := x.layout
  let mut b ← x.body
  if l.has ".eh_frame_hdr" then
    let data ← x.frameHeader b
    require (data.size == l.size ".eh_frame_hdr") "wrong size of .eh_frame_hdr"
    b ← put b (l.offset ".eh_frame_hdr") data
  let (tail,at_) := x.directory
  b ← put b 0 (x.fileHeader at_ ++ x.segmentTable)
  b := b ++ tail
  return b

end Image
end SystemLink
