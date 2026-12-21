import LinkReferenceDynamic
import LinkReferenceInput

/-! Decode the GNU C++ single-CIE profile. The personality is indirect,
and the language-specific data areas (LSDAs) use function-relative call
sites. Keep those tables intact when packing both code and read-only data. -/
namespace LinkReference.Dynamic.Cxx
open LinkObjects Relr.Elf Relr.Elf.Objects

def personality := ascii "__gxx_personality_v0"
def reference := ascii "DW.ref.__gxx_personality_v0"
def stdlib := ascii "libstdc++.so.6"
def abi := ascii "CXXABI_1.3"

def functions : List Import :=
  [⟨personality,2,stdlib,some abi⟩,
   ⟨ascii "__cxa_begin_catch",2,stdlib,some abi⟩,
   ⟨ascii "__cxa_end_catch",2,stdlib,some abi⟩,
   ⟨ascii "_ZSt24__throw_out_of_range_fmtPKcz",2,stdlib,some (ascii "GLIBCXX_3.4.20")⟩,
   ⟨ascii "_ZSt17__throw_bad_allocv",2,stdlib,some (ascii "GLIBCXX_3.4")⟩,
   ⟨ascii "_Unwind_Resume",2,ascii "libgcc_s.so.1",some (ascii "GCC_3.0")⟩]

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

/-- Omitted LPStart denotes the function start. The only permitted
action is an unchained catch-all with a null type entry. A cleanup
has a landing pad but no action. Typed catches require RTTI relocations. -/
def lsda (b : ByteArray) (start limit len : Nat) : ResultOf (List Nat) := do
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
      (action == 0 || (pad > 0 && action == 1 && handler))) "invalid C++ call site"
    prev := pc+range
    pos := next
    used := used || action != 0
  need (pos == stop && used == handler) "inconsistent C++ actions"
  let last := if handler then p+dist else stop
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
  slot : Nat
  size : Nat
  records : List Record

private def pcTarget (b : ByteArray) (f : FileInfo) (p off : Nat) : ResultOf Objects.Symbol := do
  need (number b p 8 == off && number b (p+8) 4 == 2) "expected PC32 unwind relocation"
  let some s := f.symbols[number b (p+12) 4]? | throw "bad C++ unwind symbol"
  return s

private def readFrames (b : ByteArray) (f : FileInfo) (u : UnitFile) (eh : Section)
    (tables : List Part) : ResultOf Input := do
  let [rela] := tablesFor f eh | throw "expected C++ unwind RELA"
  need (eh.kind == 1 && eh.flags == 2 && eh.size ≥ 32 &&
    (f.symbols.toList.all fun s => s.sect != eh.index || s.name.isEmpty) &&
    rela.kind == 4 && rela.link == f.table && rela.stride == 24 && rela.size%48 == 24 &&
    rela.size ≥ 72 &&
    Relr.Store.read (bytes b) eh.start 32 == Cfi.exceptionCie [0,0,0,0]) "invalid zPLR CIE"
  let sym ← pcTarget b f rela.start 19
  let some slot := u.parts.find? (·.block.id == sym.sect) | throw "missing personality slot"
  let some sec := f.sections[sym.sect]? | throw "bad personality section"
  let [r] := tablesFor f sec | throw "expected personality relocation"
  need (sym.name == reference && sym.info == 0x21 && sym.other == 2 && sym.value == 0 &&
    sym.size == 8 && number b (rela.start+16) 8 == 0 &&
    slot.name == ascii ".data.rel.local.DW.ref.__gxx_personality_v0" && slot.flags == 0x203 &&
    slot.alignment == 8 && slot.size == 8 && r.size == 24 && r.flags == 0x240 &&
    number b sec.start 8 == 0 && number b r.start 8 == 0 && number b (r.start+8) 4 == 1 &&
    number b (r.start+16) 8 == 0 &&
    f.symbols[number b (r.start+12) 4]?.any (fun s => s.sect == 0 && s.name == personality) &&
    u.object.groups == [⟨key reference,[sym.sect,r.index]⟩]) "invalid personality reference"
  let mut records := []
  let mut off := 32
  for i in [:rela.size/48] do
    let p := rela.start + 24 + 48*i
    let q := eh.start+off
    let next := Cfi.stop b eh off
    let len := number b (q+12) 4
    let code ← pcTarget b f p (off+8)
    let table ← pcTarget b f (p+24) (off+17)
    need (off+21 ≤ next && next ≤ eh.size && next%4 == 0 && number b (q+4) 4 == off+4 &&
      number b (q+8) 4 == 0 && number b (q+16) 5 == 4 &&
      Cfi.codeRange b f p len && table.info == 3 && table.value == 0 && table.size == 0 &&
      tables.any (·.block.id == table.sect)) "invalid C++ FDE"
    let some t := f.sections[table.sect]? | throw "missing LSDA"
    let addend := number b (p+40) 8
    let payload ← lsda b (t.start+addend) (t.start+t.size) len
    let codeBytes := Relr.Store.read (bytes b) (q+21) (next-off-21)
    let frame : Frames.Record := ⟨code.sect,number b (p+16) 8,len,codeBytes⟩
    records := Record.mk off frame table.sect addend payload :: records
    off := next
  need (off == eh.size && tables.all fun t => records.any (·.table == t.block.id))
    "incomplete C++ frame coverage"
  return ⟨sym.sect,eh.size,records.reverse⟩

/-- Only the glibc frontend enables exception tables. All ordinary
parts still go through the runtime object reader, including TLS fields
and the relocation on the personality pointer. -/
def read (b : ByteArray) (f : FileInfo) : ResultOf (UnitFile × Option Input) := do
  inspectSections b f (exceptions := true)
  let md ← metadata 0 b .runtime f
  let named ← (f.sections.toList.filter fun s => s.size > 0 && s.flags &&& 2 != 0).mapM fun s => do
    let name ← nameAt b md.strings (number b (number b 40 8 + s.index*64) 4)
    pure (s,name)
  if !named.any (fun x => isExceptionTable x.2) then
    let u ← unitFile 0 b .runtime
    need u.object.groups.isEmpty "unsupported group"
    return (u,none)
  let [(eh,_)] := named.filter fun x => isUnwind x.2 | throw "missing C++ unwind section"
  let mut parts := []
  for (s,_) in named do
    if s.index == eh.index then continue
    let some (p,[]) ← readPart 0 b .runtime f md s | throw "unsupported C++ contribution"
    if isExceptionTable p.name then need (tablesFor f s).isEmpty "unsupported LSDA relocation"
    parts := p :: parts
  let u : UnitFile := ⟨md.object,parts.reverse,constants 0 f⟩
  let tables := u.parts.filter (isExceptionTable ·.name)
  return (u,some (← readFrames b f u eh tables))

end LinkReference.Dynamic.Cxx
