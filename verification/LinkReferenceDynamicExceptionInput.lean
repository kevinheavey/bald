import LinkReferenceDynamicLsda

/-! Decode GCC, Clang and rustc exception frames. The personality is indirect,
and the language-specific data areas (LSDAs) use function-relative call
sites. Preserve the actions and track the type fields needing relocation. -/
namespace LinkReference.Dynamic
namespace Exceptions
open LinkObjects Relr.Elf Relr.Elf.Objects

structure Record where
  language : Language
  off : Nat
  frame : Frames.Record
  table : Nat
  addend : Nat
  payload : List Nat
  types : List Handler

structure Input where
  language : Language
  uses : List RustStd.Use
  slots : List Slot
  size : Nat
  plain : List Frames.Record
  origin : Nat
  records : List Record

private def pcTarget (b : ByteArray) (f : FileInfo) (p off : Nat) : ResultOf Objects.Symbol := do
  need (number b p 8 == off && number b (p+8) 4 == 2) "expected PC32 unwind relocation"
  let some s := f.symbols[number b (p+12) 4]? | throw "bad exception frame symbol"
  return s

/-- Canonical output places all zR records first, then one group per
personality. The offsets refer to the newly placed FDEs. -/
def recordBytes (r : Record) := 21+r.frame.instructions.length

def position : Nat → List Record → List Record
  | _, [] => []
  | p, r::rs => {r with off := p} :: position (p + recordBytes r) rs

def ordinarySize (plain : List Frames.Record) :=
  if plain.isEmpty then 0 else 24+(plain.map fun r => 16+r.instructions.length).sum

def grouped (lang : Language) (uses : List RustStd.Use) (slots : List Slot)
    (plain : List Frames.Record) (rs : List Record) (start := 0) : Input :=
  let origin := start+ordinarySize plain
  ⟨lang,uses,slots,origin+32+(rs.map recordBytes).sum,plain,origin,position (origin+32) rs⟩

private def exceptionRecord (lang : Language) (b : ByteArray) (f : FileInfo) (u : UnitFile)
    (eh : Section) (tables : List Part) (off origin p : Nat) : ResultOf Record := do
  let q := eh.start+off
  let next := Cfi.stop b eh off
  let len := number b (q+12) 4
  let code ← pcTarget b f p (off+8)
  let table ← pcTarget b f (p+24) (off+17)
  need (off+21 ≤ next && next ≤ eh.size && next%4 == 0 && number b (q+4) 4 == off+4-origin &&
    number b (q+8) 4 == 0 && number b (q+16) 5 == 4 &&
    Cfi.codeRange b f p len && table.info == 3 && table.value == 0 && table.size == 0 &&
    tables.any (·.block.id == table.sect)) "invalid exception FDE"
  let some t := f.sections[table.sect]? | throw "missing LSDA"
  let addend := number b (p+40) 8
  let (payload,terminal) ← lsda lang b (t.start+addend) (t.start+t.size) len
  let types ← handlers b f u t (addend+payload.length) terminal
  let codeBytes := Relr.Store.read (bytes b) (q+21) (next-off-21)
  let frame : Frames.Record := ⟨code.sect,number b (p+16) 8,len,codeBytes⟩
  return ⟨lang,off,frame,table.sect,addend,payload,types⟩

/-- A GNU FDE can refer past another CIE to a previously emitted
group. Select the encoding by its actual backlink, not by adjacency.
An ordinary record consumes one RELA, an exception record consumes
two and its CIE consumes the personality relocation. -/
private def readFrames (lang : Language) (uses : List RustStd.Use) (b : ByteArray)
    (f : FileInfo) (u : UnitFile) (eh : Section) (tables : List Part)
    (checkedGroups : Nat) : ResultOf Input := do
  let [rela] := tablesFor f eh | throw "expected exception frame RELA"
  let llvm := eh.kind == Cfi.x86Unwind
  need ((llvm || (!lang.rustStd && eh.kind == 1)) && eh.flags == 2 && eh.size ≥ 32 &&
    (f.symbols.toList.all fun s => s.sect != eh.index || s.name.isEmpty) &&
    rela.kind == 4 && rela.link == f.table && rela.stride == 24 && rela.size%24 == 0)
    "invalid exception frame section"
  let limit := rela.start+rela.size
  let mut p := rela.start
  let mut off := 0
  let mut simple : Option Nat := none
  let mut special : Option (Nat × Slot) := none
  let mut plain := []
  let mut records := []
  for _ in [:rela.size/24+1] do
    if off == eh.size then break
    let q := eh.start+off
    need (off+8 ≤ eh.size) "truncated exception frame"
    let link := number b (q+4) 4
    if link == 0 then
      if off+24 ≤ eh.size && Cfi.isCie b q then
        need simple.isNone "duplicate ordinary CIE"
        simple := some off
        off := off+24
      else
        need (special.isNone && off+32 ≤ eh.size && p+24 ≤ limit &&
          Relr.Store.read (bytes b) q 32 == Cfi.exceptionCie [0,0,0,0]) "invalid zPLR CIE"
        let sym ← pcTarget b f p (off+19)
        need (number b (p+16) 8 == 0) "invalid personality addend"
        let data := if llvm then ascii ".data." ++ lang.reference else lang.data
        let slot ← readSlot b f u sym lang.reference data lang.personality llvm
        special := some (off,slot)
        off := off+32
        p := p+24
      continue
    if let some origin := simple.filter (fun i => link == off+4-i) then
      need (p+24 ≤ limit && Cfi.record b f eh off p origin) "invalid exception FDE or ordinary CIE backlink"
      let sym ← pcTarget b f p (off+8)
      let next := Cfi.stop b eh off
      let code := Relr.Store.read (bytes b) (q+16) (next-off-16)
      plain := Frames.Record.mk sym.sect (number b (p+16) 8) (number b (q+12) 4) code :: plain
      off := next
      p := p+24
    else
      let some (origin,_) := special | throw "unknown exception CIE"
      need (p+48 ≤ limit) "missing LSDA relocation"
      records := (← exceptionRecord lang b f u eh tables off origin p) :: records
      off := Cfi.stop b eh off
      p := p+48
  let some (_,personality) := special | throw "missing exception CIE"
  need (!records.isEmpty && simple.isSome == !plain.isEmpty && off == eh.size &&
    p == limit && tables.all fun t => records.any (·.table == t.block.id))
    "incomplete exception frame coverage"
  need (decide (records.Pairwise fun a b => a.table ≠ b.table ∨
    a.addend+a.payload.length ≤ b.addend ∨ b.addend+b.payload.length ≤ a.addend))
    "overlapping exception tables"
  let types := records.flatMap Record.types
  need ((tables.flatMap fun t => t.block.sites.filter (·.kind != .literal)).length == types.length)
    "unsupported LSDA relocation"
  let shared := (types.map Handler.slot).filter fun s => !s.reference.isEmpty
  let slots := personality :: shared.eraseDups
  need (slots.length + checkedGroups == u.object.sectionGroups.length && decide (slots.map Slot.id).Nodup)
    "unexpected exception group"
  let x := grouped lang uses slots plain.reverse records.reverse
  need (x.size == eh.size) "inconsistent frame group size"
  return x

/-- Both glibc PIEs and language DSOs use this reader. Rust text also
permits indirect calls. The runtime object reader handles ordinary
fields and the relocation on the personality pointer. -/
def read (lang : Language) (b : ByteArray) (f : FileInfo) (batch := false)
    (checkedGroups : Nat := 0) :
    ResultOf (UnitFile × Option Input) := do
  inspectSections b f (exceptions := true)
  let md ← metadata 0 b .runtime f
  let named ← (f.sections.toList.filter fun s => s.size > 0 && s.flags &&& 2 != 0).mapM fun s => do
    let name ← nameAt b md.strings (number b (number b 40 8 + s.index*64) 4)
    pure (s,name)
  if !named.any (fun x => isExceptionTable x.2) then
    need (!lang.rustStd) "expected Rust exception tables"
    let u ← unitFile 0 b .runtime
    need u.object.sectionGroups.isEmpty "unsupported group"
    return (u,none)
  let [(eh,_)] := named.filter fun x => isUnwind x.2 | throw "missing exception frame section"
  let mut parts := []
  let mut uses := []
  for (s,name) in named do
    if s.index == eh.index || LinkProperty.note s name then continue
    -- In a batch, defer ordinary text, data and TLS relocations to
    -- regular resolution. The exception edges are checked here.
    if batch && !isExceptionTable name && (s.flags &&& 0x200 == 0 || s.flags &&& 4 != 0) then
      parts := (← Batch.payload 0 b f md s name) :: parts
      continue
    if lang.rustStd && s.flags &&& 4 != 0 then
      let (p,calls) ← RustStd.text b f md s name
      parts := p :: parts
      uses := uses ++ calls
      continue
    let some (p,[]) ← readPart 0 b .runtime f md s | throw "unsupported exception contribution"
    parts := p :: parts
  let u : UnitFile := ⟨md.object,parts.reverse,constants 0 f⟩
  let tables := u.parts.filter (isExceptionTable ·.name)
  return (u,some (← readFrames lang uses b f u eh tables checkedGroups))

end Exceptions
end LinkReference.Dynamic
