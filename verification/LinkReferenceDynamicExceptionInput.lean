import LinkReferenceDynamicRustStd

/-! Decode the GCC and rustc exception frames. The personality is indirect,
and the language-specific data areas (LSDAs) use function-relative call
sites. Keep those tables intact when packing both code and read-only data. -/
namespace LinkReference.Dynamic
namespace Cxx
open LinkObjects Relr.Elf Relr.Elf.Objects

def personality := ascii "__gxx_personality_v0"
def reference := ascii "DW.ref.__gxx_personality_v0"
def stdlib := ascii "libstdc++.so.6"
def abi := ascii "CXXABI_1.3"

def resume : Import :=
  ⟨ascii "_Unwind_Resume",2,ascii "libgcc_s.so.1",some (ascii "GCC_3.0")⟩

def functions : List Import :=
  [⟨personality,2,stdlib,some abi⟩,
   ⟨ascii "__cxa_begin_catch",2,stdlib,some abi⟩,
   ⟨ascii "__cxa_end_catch",2,stdlib,some abi⟩,
   ⟨ascii "_ZSt24__throw_out_of_range_fmtPKcz",2,stdlib,some (ascii "GLIBCXX_3.4.20")⟩,
   ⟨ascii "_ZSt17__throw_bad_allocv",2,stdlib,some (ascii "GLIBCXX_3.4")⟩,
   resume]

end Cxx
namespace Exceptions
open LinkObjects Relr.Elf Relr.Elf.Objects

inductive Language where
  | cxx
  | rust (soname : Name)

def Language.rustStd : Language → Bool
  | .cxx => false
  | .rust _ => true

def Language.personality : Language → Name
  | .cxx => Cxx.personality
  | .rust _ => RustStd.personality

def Language.reference : Language → Name
  | .cxx => Cxx.reference
  | .rust _ => ascii "DW.ref.rust_eh_personality"

def Language.data : Language → Name
  | .cxx => ascii ".data.rel.local.DW.ref.__gxx_personality_v0"
  | .rust _ => ascii ".data.DW.ref.rust_eh_personality"

def Language.library : Language → Name
  | .cxx => Cxx.stdlib
  | .rust name => name

def Language.version : Language → Option Relr.Dynamic.Version
  | .cxx => some ⟨Cxx.abi,false,some Cxx.stdlib⟩
  | .rust _ => none

private def uleb (b : ByteArray) (start limit : Nat) : ResultOf (Nat × Nat) := do
  let mut n := 0
  for i in [:5] do
    need (start+i < limit) "truncated LSDA integer"
    let byte := bytes b (start+i)
    n := n + byte%128 * 128^i
    if byte < 128 then
      need (n < 2^31 && (i == 0 || byte != 0)) "invalid LSDA integer"
      return (n,start+i+1)
  throw "oversize LSDA integer"

/-- Omitted LPStart denotes the function start. A cleanup has a pad but
no action. GCC emits one null catch-all type. For catch_unwind, LLVM
also emits a negative filter with a terminated empty exception list. -/
def lsda (lang : Language) (b : ByteArray) (start limit len : Nat) : ResultOf (List Nat) := do
  let encoding := bytes b (start+1)
  need (start+2 ≤ limit && bytes b start == 255 && (encoding == 255 || encoding == 0x9b))
    "unsupported LSDA header"
  let handler := encoding == 0x9b
  let (dist,p) ← if handler then uleb b (start+2) limit else pure (0,start+2)
  need (p < limit && bytes b p == 1) "expected ULEB128 call sites"
  let (size,first) ← uleb b (p+1) limit
  let stop := first+size
  need (size > 0 && stop ≤ limit) "invalid call-site table size"
  let mut prev := 0
  let mut pos := first
  let mut used := false
  for _ in [:size/4+1] do
    if pos == stop then break
    let (pc,a) ← uleb b pos stop
    let (range,c) ← uleb b a stop
    let (pad,d) ← uleb b c stop
    let (action,next) ← uleb b d stop
    need (prev ≤ pc && range > 0 && pc+range ≤ len && pad < len &&
      (action == 0 || (pad > 0 && handler && (action == 1 || (lang.rustStd && action == 3)))))
      "invalid exception call site"
    prev := pc+range
    pos := next
    used := used || action != 0
  need (pos == stop && used == handler) "inconsistent exception actions"
  let last := if handler then p+dist else stop
  if handler && lang.rustStd then
    need (stop+8 ≤ last && last ≤ stop+11 && last < limit &&
      number b stop 4 == 0x1007f && number b (stop+4) (last-stop-3) == 0)
      "expected Rust catch and filter actions"
    return Relr.Store.read (bytes b) start (last-start+1)
  if handler then
    need (stop+6 ≤ last && last ≤ stop+9 && last ≤ limit && bytes b stop == 1 &&
      number b (stop+1) (last-stop-1) == 0) "expected C++ catch-all"
  return Relr.Store.read (bytes b) start (last-start)

structure Record where
  off : Nat
  frame : Frames.Record
  table : Nat
  addend : Nat
  payload : List Nat

structure Input where
  language : Language
  uses : List RustStd.Use
  slot : Nat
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
  let some slot := u.parts.find? (·.block.id == sym.sect) | throw "missing personality slot"
  let some sec := f.sections[sym.sect]? | throw "bad personality section"
  let [r] := tablesFor f sec | throw "expected personality relocation"
  need (sym.name == lang.reference && sym.info == 0x21 && sym.other == 2 && sym.value == 0 &&
    sym.size == 8 && number b (first+16) 8 == 0 &&
    slot.name == lang.data && slot.flags == 0x203 &&
    slot.alignment == 8 && slot.size == 8 && r.size == 24 && r.flags == (if lang.rustStd then 0x200 else 0x240) &&
    number b sec.start 8 == 0 && number b r.start 8 == 0 && number b (r.start+8) 4 == 1 &&
    number b (r.start+16) 8 == 0 &&
    f.symbols[number b (r.start+12) 4]?.any (fun s => s.sect == 0 && s.name == lang.personality) &&
    u.object.groups == [⟨key lang.reference,[sym.sect,r.index]⟩]) "invalid personality reference"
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
    let payload ← lsda lang b (t.start+addend) (t.start+t.size) len
    let codeBytes := Relr.Store.read (bytes b) (q+21) (next-off-21)
    let frame : Frames.Record := ⟨code.sect,number b (p+16) 8,len,codeBytes⟩
    records := Record.mk off frame table.sect addend payload :: records
    off := next
  need (off == eh.size && tables.all fun t => records.any (·.table == t.block.id))
    "incomplete exception frame coverage"
  return ⟨lang,uses,sym.sect,eh.size,plain.reverse,origin,records.reverse⟩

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
    if isExceptionTable p.name then need (tablesFor f s).isEmpty "unsupported LSDA relocation"
    parts := p :: parts
  let u : UnitFile := ⟨md.object,parts.reverse,constants 0 f⟩
  let tables := u.parts.filter (isExceptionTable ·.name)
  return (u,some (← readFrames lang uses b f u eh tables))

end Exceptions
end LinkReference.Dynamic
