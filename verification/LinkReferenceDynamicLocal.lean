import LinkReferenceDynamicExecTls
import LinkReferenceDynamicIndirect
import LinkReferenceDynamicTlsStaticInput

/-! Direct binding is possible for local definitions and definitions
in the main executable. An absolute pointer still needs a load bias,
so keep its addend in a RELATIVE relocation. -/
namespace LinkReference.Dynamic.Batch
open Relr.Elf Relr.Elf.Objects

structure Local where
  label : String
  value : Nat
  kind : Nat

def localSymbol (gs : List Group) (file : Nat) (s : Objects.Symbol) : Except String Local := do
  need (s.sect != 0 && (s.kind ≤ 3 || s.kind == 6 || s.kind == 10) && s.other ≤ 3) "invalid local relocation target"
  let (p,x) ← locate gs (s.sect + LinkIndex.stride * file)
  need ((s.kind == 6) == LinkObjects.isTls x.part.flags) "local TLS type mismatch"
  need (s.value+s.size ≤ x.part.size && (s.kind != 3 || (s.value == 0 && s.size == 0)))
    "local symbol outside input"
  return ⟨p.label,x.addr+s.value,s.kind⟩

def regularSymbol (gs : List Group) (s : Objects.Symbol) : Except String Local := do
  let some g := gs.find? (·.piece.sec.index == s.sect) | throw "missing regular definition"
  return ⟨g.piece.label,s.value,s.kind⟩

inductive Action where
  | dynamic (ref : Reference) (opcodeSize : Nat)
  | got (access : Access)
  | lea (access : Access)
  | bound (access : FixedAccess)
  | relative (pointer : LocalPointer)
  | direct (field : Direct) (opcodeSize : Nat)
  | resolver (use : Indirect.Use)
  | tls (use : ExecTls.Use)
  | imported (use : TlsUse.Use) (helper : Nat)
  | privateTls (use : TlsLocal.Access) (helper : Nat)
  | staticTls (use : TlsLocal.StaticAccess)

def Action.staticUse : Action → Option TlsLocal.StaticAccess
  | .staticTls u => some u
  | _ => none

def Action.importedUse : Action → Option TlsUse.Use
  | .imported u _ => some u
  | _ => none

def Action.localUse : Action → Option TlsLocal.Access
  | .privateTls u _ => some u
  | _ => none

def Action.thread : Action → Option ExecTls.Use
  | .tls r => some r
  | _ => none

def Action.symbolic : Action → Option Reference
  | .dynamic r _ => some r
  | .privateTls u i => if u.lookup && !TlsUse.viaGot u.callKind then some (u.call i) else none
  | .imported u i => if u.slot.model == .gd && !TlsUse.viaGot u.callKind then some (u.call i) else none
  | _ => none

def Action.access : Action → Option Access
  | .got r | .lea r => some r
  | .privateTls u i => if u.lookup && TlsUse.viaGot u.callKind then some (u.indirect i) else none
  | .imported u i => if u.slot.model == .gd && TlsUse.viaGot u.callKind then some (u.access i) else none
  | _ => none

def Action.resolution : Action → Option Indirect.Use
  | .resolver u => some u
  | _ => none

def Action.load : Action → Option Access
  | .resolver u => u.load
  | .lea r => some r
  | _ => none

def Action.fixed : Action → Option FixedAccess
  | .bound r => some r
  | _ => none

def Action.pointer : Action → Option LocalPointer
  | .relative p => some p
  | _ => none

def Action.field : Action → Option Direct
  | .direct r _ => some r
  | _ => none

structure Span where
  label : String
  lo : Nat
  hi : Nat

def Action.span : Action → Span
  | .tls u => ⟨u.source,u.start,u.stop⟩
  | .imported u _ | .privateTls u _ | .staticTls u => ⟨".text",u.start,u.stop⟩
  | .dynamic r n =>
    if r.call then ⟨".text",r.offset-n,r.offset+4⟩ else ⟨r.source,r.offset,r.offset+8⟩
  | .got r | .lea r => ⟨".text",r.offset-r.operand.opcode.length,r.offset+r.operand.width⟩
  | .bound r => ⟨".text",r.offset-r.operand.opcode.length,r.offset+r.operand.width⟩
  | .relative p => ⟨p.source,p.offset,p.offset+8⟩
  | .resolver (.pointer p) => ⟨p.source,p.offset,p.offset+8⟩
  | .resolver (.branch p _) => ⟨".text",p-1,p+4⟩
  | .resolver (.got p _ op _) => ⟨".text",p-op.opcode.length,p+op.width⟩
  | .direct r n => ⟨r.source,r.offset-n,r.offset+4⟩

def Span.apart (x y : Span) : Bool :=
  x.label != y.label || x.hi ≤ y.lo || y.hi ≤ x.lo

def branchAt (b : ByteArray) (s : Section) (off kind addend : Nat) : Bool :=
  off > 0 && off+4 ≤ s.size && kind == 4 && addend == 2^64-4 &&
    [0xe8,0xe9].contains (bytes b (s.start+off-1))

/-- Clang can tail-call a runtime function with a near conditional
jump. Both opcode bytes must lie inside the contribution. -/
def conditionalAt (b : ByteArray) (s : Section) (off kind addend : Nat) : Bool :=
  off ≥ 2 && off+4 ≤ s.size && kind == 4 && addend == 2^64-4 &&
    bytes b (s.start+off-2) == 0x0f && bytes b (s.start+off-1) / 16 == 8

def localAction (b : ByteArray) (s : Section) (x : Packing.Piece) (t : Local)
    (row : Nat) : Except String Action := do
  let off := number b row 8
  let kind := number b (row+8) 4
  let raw := number b (row+16) 8
  let source := family x.part
  if t.kind == 10 then
    need (t.label == ".text") "non-code IFUNC resolver"
    if source == ".text" then
      if branchAt b s off kind raw then return .resolver (.branch (x.addr+off) t.value)
      if gotKind kind then return .resolver (.got (x.addr+off) t.value (← gotOperand b s row) false)
      let a ← Lea.read b s row x.addr 0
      return .resolver (.got a.offset t.value a.operand true)
    need (([".data",".data.rel.ro"].contains source || LinkArrays.isArray s.kind) &&
      kind == 1 && off+8 ≤ s.size && raw == 0) "invalid IFUNC pointer"
    return .resolver (.pointer ⟨source,x.addr+off,t.value⟩)
  if t.kind == 6 then
    return .tls (← ExecTls.read b s x ⟨t.label,t.value⟩ row)
  if source == ".text" && gotKind kind then
    let operand ← gotOperand b s row
    need (!operand.branch || (t.label == ".text" && t.kind != 1)) "expected local function"
    return .bound ⟨x.addr+off,⟨t.label,t.value⟩,operand⟩
  let a := LinkLayout.signed64 raw
  if [".data",".data.rel.ro"].contains source || LinkArrays.isArray s.kind then
    need (kind == 1 && off+8 ≤ s.size && (t.value : Int)+a ≥ 0)
      "invalid local R_X86_64_64 pointer"
    return .relative ⟨source,x.addr+off,t.label,((t.value : Int)+a).toNat⟩
  let opcode := if source != ".text" then 0 else if conditionalAt b s off kind raw then 2
    else if branchAt b s off kind raw then 1 else 0
  let branch := opcode != 0
  need ([".text",".rodata",".gcc_except_table"].contains source && off+4 ≤ s.size &&
    (kind == 2 || (branch && t.label == ".text" && t.kind != 1)))
    "invalid local PC32 or PLT32"
  return .direct ⟨source,x.addr+off,t.label,t.value,a,branch⟩ opcode

end LinkReference.Dynamic.Batch
