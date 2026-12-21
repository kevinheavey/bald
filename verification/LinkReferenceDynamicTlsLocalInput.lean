import LinkReferenceDynamicTls
import LinkReferenceDynamicTlsUse
import LinkReferenceInput

/-! Local-dynamic access in a shared library with private TLS data.
Every TLSLD/PLT32 pair uses the same two-word module index. Separate
DTPOFF32 fields name bytes in the module, including the zero tail. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Elf.Objects
open Relr.Dynamic.Runtime (Record)
open TlsUse (loader resolverName service rows)

structure Access where
  field : Nat
  symbol : Nat
  addend : Nat
  lookup : Bool
  label : String
  withinPart : Nat
  initial : Nat

def Access.start (u : Access) := u.field - if u.lookup then 3 else 0
def Access.stop (u : Access) := u.field + if u.lookup then 9 else 4

def Access.input (u : Access) (helper : Nat) : List Record :=
  if u.lookup then
    [⟨u.field,20,u.symbol,2^64-4,false⟩,⟨u.field+5,4,helper,2^64-4,false⟩]
  else [⟨u.field,21,u.symbol,u.addend,false⟩]

def Access.call (u : Access) : Reference := ⟨u.field+5,1,".text",2^64-4⟩

def Access.offset (u : Access) (m : Map) := addr m u.label - tlsBase m + u.withinPart

def decode (b : ByteArray) (f : FileInfo) (ts : List Piece) (text : Section) (r : Record) :
    Except String Access := do
  let some sym := f.symbols[r.index]? | throw "bad local TLS symbol"
  let some t := ts.find? (·.sec.index == sym.sect) | throw "missing local TLS definition"
  need (sym.info == 6 && sym.other == 0 && sym.value < t.sec.size)
    "expected local STT_TLS"
  let q := text.start+r.offset
  let lookup := r.kind == 20
  need ((lookup || r.kind == 21) && r.offset+4 ≤ text.size && number b q 4 == 0)
    "expected TLSLD or DTPOFF32 field"
  if lookup then
    need (r.offset ≥ 3 && r.offset+9 ≤ text.size && number b (q-3) 3 == 0x3d8d48 &&
      number b (q+4) 5 == 0xe8) "invalid local-dynamic instruction sequence"
  let v := (sym.value : Int) + if lookup then 0 else LinkLayout.signed64 r.addend
  need (0 ≤ v && v.toNat < t.sec.size) "local TLS addend outside contribution"
  return ⟨r.offset,r.index,r.addend,lookup,t.label,v.toNat,t.content.getD v.toNat 0⟩

def accesses (b : ByteArray) (f : FileInfo) (ts : List Piece) (text t : Section) (helper : Nat) :
    Except String (List Access) := do
  need (t.kind == 4 && t.link == f.table && t.info == text.index &&
    t.stride == 24 && t.size%24 == 0) "expected local TLS text RELA"
  let rs := rows b t
  let us ← (rs.filter fun r => r.kind != 4).mapM (decode b f ts text)
  need (us.any (·.lookup) && us.any (!·.lookup) && rs == us.flatMap (·.input helper))
    "unpaired TLSLD relocation or wrong addend"
  need (decide (us.Pairwise fun u v => u.stop ≤ v.start ∨ v.stop ≤ u.start))
    "overlapping local-dynamic fields"
  return us

def selected (f : FileInfo) :=
  Tls.isProvider f && f.sections.any (fun s => s.flags == 6 && s.size > 0)

structure Image where
  job : Job
  accesses : List Access

def got : Piece := ⟨".got",⟨0,1,3,0,16,0,0,0⟩,8,List.replicate 16 0⟩
def layout := planWith [⟨".got",0,16,0,0⟩]

def Access.bits (u : Access) (m : Map) :=
  if u.lookup then Relr.Dynamic.PltX86.disp (addr m ".got") (addr m ".text"+u.field+4)
  else u.offset m

def prepare (soname : Name) (b : ByteArray) (f : FileInfo) (now : Bool := false)
    (runpath : Option Name := none)
    (output : OutputOptions := {}) : Except String Image := do
  checkPath runpath
  need (!soname.isEmpty && !soname.contains 0 && !soname.contains 47 && soname != loader)
    "invalid local TLS SONAME"
  inspectSections b f
  let md ← LinkObjects.metadata 0 b .runtime f
  let (parts,frames,tables) ← contributions b f md fun s =>
    if LinkObjects.isTls s.flags then Tls.piece b md.strings s else ordinaryPiece b md.strings s
  let (ts,code) := parts.partition (fun p => LinkObjects.isTls p.sec.flags)
  let [text] := code | throw "expected one local TLS code contribution"
  let [t] := tables | throw "expected one local TLS code relocation table"
  need (!ts.isEmpty && text.label == ".text") "missing local TLS data or text"
  let globals := f.symbols.toList.filter (·.binding != 0)
  let (imports,defs) := globals.partition (·.sect == 0)
  need (decide (globals.map Objects.Symbol.name).Nodup && !defs.isEmpty &&
    defs.all fun s => s.info == 0x12 && s.other == 0 && s.sect == text.sec.index &&
      s.value < text.sec.size && !s.name.contains 64) "expected strong function exports"
  need (imports.all fun s => s.binding == 1 && s.other == 0 && s.value == 0 && s.size == 0 &&
    ((s.name == resolverName && (s.kind == 0 || s.kind == 2)) ||
      (s.name == ascii "_GLOBAL_OFFSET_TABLE_" && s.kind == 0))) "unexpected local TLS import"
  let some helper := f.symbols.toList.findIdx? fun s =>
    s.name == resolverName && s.sect == 0 && s.binding == 1 | throw "missing local TLS resolver"
  let us ← accesses b f ts text.sec t helper
  let calls := (us.filter (·.lookup)).map Access.call
  let j : Job :=
    {soname, pieces := parts ++ [got], exports := defs.map (⟨·,none,false⟩),
     imports := [service], needed := [loader], calls, now, runpath, output}
  let j ← FrameIndex.attach layout j frames fun m =>
    [⟨text.sec.index,addr m ".text",addr m ".text"⟩]
  let m := (layout j).spots
  need (us.all fun u => u.lookup || u.offset m < 2^31) "DTPOFF32 overflow"
  let ws := us.map fun u => Relr.FileHistory.word 4 false u.field (u.bits m)
  let patched := Relr.Store.queue (fun i => text.content.getD i 0) ws
  let body := Relr.Store.read patched 0 text.sec.size
  let pieces := j.pieces.map fun p => if p.label == ".text" then {p with content := body} else p
  return ⟨{j with pieces},us⟩

end LinkReference.Dynamic.TlsLocal
