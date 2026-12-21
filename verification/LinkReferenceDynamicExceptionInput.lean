import LinkReferenceDynamicLsda

/-! Decode the GCC and rustc exception frames. The personality is indirect,
and the language-specific data areas (LSDAs) use function-relative call
sites. Preserve the actions and track the type fields needing relocation. -/
namespace LinkReference.Dynamic
namespace Exceptions
open LinkObjects Relr.Elf Relr.Elf.Objects

structure Record where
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

private def readFrames (lang : Language) (uses : List RustStd.Use) (b : ByteArray)
    (f : FileInfo) (u : UnitFile) (eh : Section) (tables : List Part) : ResultOf Input := do
  let [rela] := tablesFor f eh | throw "expected exception frame RELA"
  need (eh.kind == (if lang.rustStd then Cfi.x86Unwind else 1) && eh.flags == 2 && eh.size ≥ 32 &&
    (f.symbols.toList.all fun s => s.sect != eh.index || s.name.isEmpty) &&
    rela.kind == 4 && rela.link == f.table && rela.stride == 24 && rela.size%24 == 0)
    "invalid exception frame section"
  -- LLVM can place one group of ordinary frames before the zPLR
  -- group. Stop at the next record boundary with a zero CIE id.
  let mut origin := 0
  let mut plain := []
  if lang.rustStd && Cfi.isCie b eh.start then
    origin := 24
    for i in [:rela.size/24] do
      if number b (eh.start+origin+4) 4 == 0 then break
      let p := rela.start+24*i
      need (Cfi.record b f eh origin p) "invalid ordinary Rust FDE"
      let sym ← pcTarget b f p (origin+8)
      let next := Cfi.stop b eh origin
      let code := Relr.Store.read (bytes b) (eh.start+origin+16) (next-origin-16)
      plain := Frames.Record.mk sym.sect (number b (p+16) 8)
        (number b (eh.start+origin+12) 4) code :: plain
      origin := next
    need (!plain.isEmpty) "empty ordinary frame group"
  let remaining := rela.size - plain.length*24
  let first := rela.start + plain.length*24
  need (origin+32 ≤ eh.size && remaining%48 == 24 && remaining ≥ 72 &&
    Relr.Store.read (bytes b) (eh.start+origin) 32 == Cfi.exceptionCie [0,0,0,0]) "invalid zPLR CIE"
  let sym ← pcTarget b f first (origin+19)
  need (number b (first+16) 8 == 0) "invalid personality addend"
  let personality ← readSlot b f u sym lang.reference lang.data lang.personality lang.rustStd
  let mut records := []
  let mut off := origin+32
  for i in [:remaining/48] do
    let p := first + 24 + 48*i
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
    let (payload,count) ← lsda lang b (t.start+addend) (t.start+t.size) len
    let types ← handlers b f u t (addend+payload.length) count
    let codeBytes := Relr.Store.read (bytes b) (q+21) (next-off-21)
    let frame : Frames.Record := ⟨code.sect,number b (p+16) 8,len,codeBytes⟩
    records := Record.mk off frame table.sect addend payload types :: records
    off := next
  need (off == eh.size && tables.all fun t => records.any (·.table == t.block.id))
    "incomplete exception frame coverage"
  need (decide (records.Pairwise fun a b => a.table ≠ b.table ∨
    a.addend+a.payload.length ≤ b.addend ∨ b.addend+b.payload.length ≤ a.addend))
    "overlapping exception tables"
  let types := records.flatMap Record.types
  need ((tables.flatMap fun t => t.block.sites.filter (·.kind != .literal)).length == types.length)
    "unsupported LSDA relocation"
  let slots := personality :: (types.map Handler.slot).eraseDups
  need (slots.length == u.object.groups.length && decide (slots.map Slot.id).Nodup)
    "unexpected exception group"
  return ⟨lang,uses,slots,eh.size,plain.reverse,origin,records.reverse⟩

/-- Only the glibc frontend enables exception tables. Rust text also
permits indirect calls. The runtime object reader handles ordinary
fields and the relocation on the personality pointer. -/
def read (lang : Language) (b : ByteArray) (f : FileInfo) : ResultOf (UnitFile × Option Input) := do
  inspectSections b f (exceptions := true)
  let md ← metadata 0 b .runtime f
  let named ← (f.sections.toList.filter fun s => s.size > 0 && s.flags &&& 2 != 0).mapM fun s => do
    let name ← nameAt b md.strings (number b (number b 40 8 + s.index*64) 4)
    pure (s,name)
  if !named.any (fun x => isExceptionTable x.2) then
    need (!lang.rustStd) "expected Rust exception tables"
    let u ← unitFile 0 b .runtime
    need u.object.groups.isEmpty "unsupported group"
    return (u,none)
  let [(eh,_)] := named.filter fun x => isUnwind x.2 | throw "missing exception frame section"
  let mut parts := []
  let mut uses := []
  for (s,name) in named do
    if s.index == eh.index then continue
    if lang.rustStd && s.flags &&& 4 != 0 then
      let (p,calls) ← RustStd.text b f md s name
      parts := p :: parts
      uses := uses ++ calls
      continue
    let some (p,[]) ← readPart 0 b .runtime f md s | throw "unsupported exception contribution"
    parts := p :: parts
  let u : UnitFile := ⟨md.object,parts.reverse,constants 0 f⟩
  let tables := u.parts.filter (isExceptionTable ·.name)
  return (u,some (← readFrames lang uses b f u eh tables))

end Exceptions
end LinkReference.Dynamic
