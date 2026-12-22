import LinkReferenceDynamicRuntimeOffset
import LinkReferenceDynamicRuntimeCode

/-! Decode length-preserving x86-64 rewrites in the placed function.
The register in a relaxed MOV, ADD or LEA is taken from the original
GOTTPOFF instruction, including the REX extension bit. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (read)
open Relr.Dynamic.Mixed (Image)
open TlsCompare (initial)
open ExecTls (Use)

def relaxed (op : List Nat) : List (List Nat) :=
  match op with
  | [rex,kind,m] =>
    let reg := m/8%8
    let hi := if rex == 0x4c then 1 else 0
    let prefixByte := 0x48+hi
    if kind == 0x8b then [[prefixByte,0xc7,0xc0+reg]]
    else
      let add := [prefixByte,0x81,0xc0+reg]
      if reg == 4 then [add] else [add,[0x48+5*hi,0x8d,0x80+9*reg]]
  | _ => []

def addressing (o : Image) (pc : Nat) (op : List Nat) :=
  if read (initial o) (pc-3) 3 == op then
    some (Operand.got pc (dest o pc))
  else if (relaxed op).contains (read (initial o) (pc-3) 3) then
    some (Operand.immediate pc false)
  else none

def decodeLocal (o : Image) (f : Position) (u : Use) : Option Operand := do
  let m := initial o
  match u with
  | .moduleDescriptor field =>
    let pc := f.pc field
    guard (read m (f.pc u.start) 3 == u.opcode && read m (pc+4) 2 == u.suffix)
    return .immediate pc false
  | .moduleBase field got =>
    let pc := f.pc field
    let before := read m (f.pc u.start) u.opcode.length
    if before == u.opcode then
      guard (peek 4 m pc == 0)
      return .immediate pc false
    let sub := (if got then [0x48] else []) ++ [0x31,0xc0,0x64,0x48,0x8b,0x00,0x48,0x2d]
    guard (before == sub)
    return .subtract pc
  | .indirect r => addressing o (f.pc r.offset) r.opcode
  | .direct r =>
    let pc := f.pc r.offset
    let op := r.form.opcode
    let post := r.form.suffix
    let before := read m (f.pc u.start) op.length
    guard (read m (pc+4) post.length == post)
    if before == op then return .immediate pc r.wide
    -- GD or TLSDESC can become IE even for an exported PIE definition.
    guard (!r.wide && ((r.form == .gd && before == ExecTls.tpLoad ++ [0x48,0x03,0x05]) ||
      (r.form == .desc && before == [0x48,0x8b,0x05])))
    return .got pc (dest o pc)

structure Site where
  caller : Position
  op : Operand

variable {x : Subject} {b : ByteArray}

def Site.Correct (a : Site) (s : Scan x b) (v : Template) (ref : Bool) (shift : Nat) (u : Use) :=
  u.source = ".text" ∧ u.start < u.stop ∧ covers a.caller.label u.start (u.stop-u.start) = true ∧
  Caller s ref a.caller ∧
  (isModule u = false → 0 ≤ withinPart x u ∧ withinPart x u < v.size) ∧
  decodeLocal s.obj a.caller u = some a.op ∧ a.op.Installed v s.obj s.rows (desired x v shift u)

instance (a : Site) (s : Scan x b) (v ref shift u) : Decidable (a.Correct s v ref shift u) := by
  unfold Site.Correct
  infer_instance

def findCaller (x : Subject) (o : Image) (syms : List Objects.Symbol) (ref : Bool) (start stop : Nat) :
    Except String Position := do
  let some f := x.labels.find? fun f => covers f start (stop-start)
    | throw "TLS field outside a bounded input function"
  position x o syms ref f

def localSite (s : Scan x b) (syms : List Objects.Symbol) (ref : Bool) (u : Use) :
    Except String Site := do
  let f ← findCaller x s.obj syms ref u.start u.stop
  let some op := decodeLocal s.obj f u | throw "unsupported executable TLS instruction"
  return ⟨f,op⟩

/-- Either LD returns TP and each DTPOFF is adjusted, or LD subtracts
the module size and each DTPOFF stays module-relative. Check the
choice over the whole live image, including direct calls, GOT calls
and module-base descriptors. -/
structure Locals (s : Scan x b) (v : Template) (ref : Bool) where
  shift : Nat
  mode : shift = 0 ∨ (shift = v.delta ∧ x.tls.any isModule = true)
  hits : List (Use × Site)
  complete : hits.map Prod.fst = x.tls
  checked : ∀ p ∈ hits, p.2.Correct s v ref shift p.1

def locals (s : Scan x b) (v : Template) (ref : Bool) : Except String (Locals s v ref) := do
  let syms := s.syms
  let hits ← x.tls.mapM fun u => do return (u,← localSite s syms ref u)
  let ⟨all⟩ ← Extended.require (hits.map Prod.fst = x.tls) "incomplete TLS use list"
  if h : ∀ p ∈ hits, p.2.Correct s v ref 0 p.1 then
    return ⟨0,.inl rfl,hits,all,h⟩
  if h : x.tls.any isModule = true ∧ ∀ p ∈ hits, p.2.Correct s v ref v.delta p.1 then
    return ⟨v.delta,.inr ⟨rfl,h.1⟩,hits,all,h.2⟩
  throw "different executable TLS operand or caller"

end LinkReference.Dynamic.RuntimeCompare
