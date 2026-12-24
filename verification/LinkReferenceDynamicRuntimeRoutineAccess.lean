import LinkReferenceDynamicRuntimeCrt
import LinkReferenceDynamicTlsUse

/-! Decode the straight-line prefix of a private startup function.
Only a complete instruction sequence backed by checked relocations can
stand for an address-independent request. Keep every other byte. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application
open Relr.Elf
open Relr.Dynamic.Runtime (Record)
open Crt (View)
open TlsCompare (initial)

namespace PrivateTls

def offset (s : View) (r : Record) :=
  if r.kind == 16 then peek 8 (initial s.obj) (r.offset+8) else r.addend

inductive Form where
  | ie (op : Nat)
  | gd | ld | desc
  deriving DecidableEq

end PrivateTls

namespace Routines

/-- GD calls use either PLT32 or a GOT load. LD has different
instruction lengths in these two cases. The IE rewrites retain the
full original width and have exact, independently checked opcodes. -/
inductive Encoding where
  | load (op : Nat)
  | desc | descIE
  | gd (indirect : Bool) | gdIE
  | ld (indirect : Bool)
  deriving DecidableEq

def Encoding.width : Encoding → Nat
  | .load _ => 7
  | .desc | .descIE => 9
  | .gd _ | .gdIE => 16
  | .ld got => if got then 13 else 12

def Encoding.displacement : Encoding → Nat
  | .gd _ => 4
  | .gdIE => 12
  | _ => 3

def Encoding.resolver : Encoding → Option Bool
  | .gd got | .ld got => some got
  | _ => none

def Encoding.form : Encoding → PrivateTls.Form
  | .load op => .ie op
  | .desc | .descIE => .desc
  | .gd _ | .gdIE => .gd
  | .ld _ => .ld

def Encoding.model : Encoding → TlsUse.Model
  | .gd _ | .ld _ => .gd
  | .desc => .desc
  | _ => .ie

def decode (s : View) (q : Nat) : Option Encoding := do
  let m := initial s.obj
  let op := peek 3 m q
  if op == 0x058d48 && peek 2 m (q+7) == 0x10ff then return .desc
  if op == 0x058b48 && peek 2 m (q+7) == 0x9066 then return .descIE
  if (m q == 0x48 || m q == 0x4c) && (m (q+1) == 0x8b || m (q+1) == 3) &&
      m (q+2) &&& 0xc7 == 5 then return .load op
  if op == 0x3d8d48 then
    if m (q+7) == 0xe8 then return .ld false
    guard (peek 2 m (q+7) == 0x15ff)
    return .ld true
  if Crt.bytesAt s q (ExecTls.tpLoad ++ [0x48,3,5]) then return .gdIE
  guard (peek 4 m q == 0x3d8d4866)
  let call := peek 4 m (q+8)
  guard (call == 0xe8486666 || call == 0x15ff4866)
  return .gd (call == 0x15ff4866)

/-- Skip only complete instructions with known lengths. In particular,
do not look inside immediates or displacements for another operation.
The bytes skipped here still have to compare exactly in indexed bodies. -/
def step (s : View) (p stop : Nat) : Nat :=
  let m := initial s.obj
  let op := m p
  let b := m (p+1)
  if op == 0x55 || op == 0x53 || op == 0x50 then 1
  else if peek 3 m p == 0xe58948 then 3
  else if peek 3 m p == 0xec8348 then 4
  else if [0x0b0f0274,0x0b0f0275].contains (peek 4 m p) then 4 -- je/jne over ud2
  else if (op == 0x74 || op == 0x75) && b < 128 && p+2+b < stop && m (p+2+b) == 0xc3 then 2
  else if op == 0x64 && b == 0x8b && m (p+2) < 0x40 && ![4,5].contains (m (p+2) &&& 7) then 3
  else if op == 0x64 && Crt.bytesAt s p [0x64,0x48,3,4,0x25,0,0,0,0] then 9
  else if op == 0x8b && b &&& 0xc7 == 0x80 then 6
  else if op == 0x8b && b &&& 0xc7 == 0 then 2
  else if [1,0x29,0x85,0x89,0x8b,0x31,0xd1].contains op && b ≥ 0xc0 then 2
  else if [0x83,0xc1,0x6b].contains op && b ≥ 0xc0 then 3
  else if op == 0x8d && b &&& 0xc0 == 0x40 && b &&& 7 != 4 then 3
  else if op == 0x8d && b &&& 0xc7 == 4 && m (p+2) &&& 7 != 5 then 3
  else 0

structure Site where
  start : Nat
  code : Encoding
  deriving DecidableEq

def Site.field (a : Site) := a.start+a.code.displacement
def Site.stop (a : Site) := a.start+a.code.width

/-- GCC can move the exceptional path of a guard to a separate
two-byte UD2 function. Record the branch condition and position,
checking the executable destination before abstracting the disp32. -/
structure Trap where
  start : Nat
  opcode : Nat
  deriving DecidableEq

def Trap.Valid (a : Trap) (s : View) (p n : Nat) :=
  let q := p+a.start
  let dst := dest s.obj (q+2)
  a.start+6 ≤ n ∧ (a.opcode = 0x840f ∨ a.opcode = 0x850f) ∧
  Code s.obj s.rows q 6 ∧ peek 2 (initial s.obj) q = a.opcode ∧
  Target s.obj (q+2) dst ∧ Code s.obj s.rows dst 2 ∧ peek 2 (initial s.obj) dst = 0x0b0f

instance (a : Trap) (s p n) : Decidable (a.Valid s p n) := by unfold Trap.Valid; infer_instance

structure Prefix where
  sites : List Site := []
  traps : List Trap := []

def scan (s : View) (p n : Nat) : Nat → Nat → Prefix → Prefix
  | 0,_,acc => acc
  | fuel+1,i,acc =>
    if i ≥ n then acc else
    match decode s (p+i) with
    | some e =>
      let a : Site := ⟨i,e⟩
      if a.stop ≤ n then scan s p n fuel a.stop {acc with sites := a::acc.sites} else acc
    | none =>
      let a : Trap := ⟨i,peek 2 (initial s.obj) (p+i)⟩
      if decide (a.Valid s p n) then scan s p n fuel (i+6) {acc with traps := a::acc.traps}
      else
        let k := step s (p+i) (p+n)
        if k == 0 then acc else scan s p n fuel (i+k) acc

def decoded (s : View) (p n : Nat) := scan s p n n (Crt.skip s p-p) {}

def sites (s : View) (p n : Nat) := (decoded s p n).sites.reverse

def traps (s : View) (p n : Nat) := (decoded s p n).traps.reverse

@[macro_inline] def trap (s : View) (p n : Nat) : Nat → Option Trap :=
  let guards := traps s p n
  fun i => guards.find? fun a => a.start+2 ≤ i && i < a.start+6

inductive Binding where
  | address (name : Name) (size : Nat)
  | symbol (name : Name) (size : Nat)
  | owned (offset : Nat)
  deriving DecidableEq

def Binding.tls : Binding → Bool
  | .address .. => false
  | _ => true

structure Operation where
  site : Site
  target : Binding
  deriving DecidableEq

def Defined (s : View) (i info : Nat) (name : Name) (size : Nat) :=
  0 < i ∧ ∃ d ∈ s.obj.raw[i]?, d.info = info ∧
    0 < d.shndx ∧ d.shndx < 0xff00 ∧ d.visibility = 0 ∧ d.name = name ∧
    s.obj.size i = size ∧ s.obj.ver.entries[i]? = some none

def Owner (s : View) (e : Encoding) (slot v : Nat) (r : Record) :=
  v < (TlsLocal.segment s.obj).memsz ∧
  match e.model with
  | .ie => r = Record.mk slot 18 0 v false
  | .desc => r = Record.mk slot 36 0 v r.plt
  | .gd => r = Record.mk slot 16 0 0 false ∧ Mapped s.obj s.rows (slot+8) 8 ∧
      peek 8 (initial s.obj) (slot+8) = v ∧ (e.form = .ld → v = 0)

instance (s i info name size) : Decidable (Defined s i info name size) := by
  unfold Defined
  infer_instance

instance (s e slot v r) : Decidable (Owner s e slot v r) := by
  unfold Owner
  split <;> infer_instance

def Encoding.mov : Encoding → Bool
  | .load op => op / 256 % 256 == 0x8b
  | _ => false

def Operation.Row (a : Operation) (s : View) (slot : Nat) (r : Record) :=
  let e := a.site.code
  match a.target with
  | .address name size =>
    e.mov = true ∧
    r = Record.mk slot 6 r.index 0 false ∧ Defined s r.index 0x11 name size
  | .symbol name size =>
    e.form ≠ PrivateTls.Form.ld ∧ TlsUse.RowsAt e.model slot r.index r.plt s.rows ∧
      Defined s r.index 0x16 name size
  | .owned v => Owner s e slot v r

instance (a : Operation) (s slot r) : Decidable (a.Row s slot r) := by
  dsimp only [Operation.Row]
  split <;> infer_instance

def Operation.Valid (a : Operation) (s : View) (p n : Nat) :=
  let f := p+a.site.field
  let slot := dest s.obj f
  let e := a.site.code
  decode s (p+a.site.start) = some e ∧ a.site.stop ≤ n ∧ Target s.obj f slot ∧
  (∃ r ∈ s.rows, r.offset = slot ∧ a.Row s slot r) ∧
  (e.model = .ie → a.target.tls = true → ((s.obj.dir.ts.lookup 30).getD 0).testBit 4 = true) ∧
  (∀ got ∈ e.resolver,
    let i := s.obj.raw.findIdx (·.name == TlsUse.resolverName)
    let call := p+a.site.stop-4
    Imported s.obj i TlsUse.service ∧
    Branch s.obj s.rows call got (cell s.obj call got) i)

instance (a : Operation) (s p n) : Decidable (a.Valid s p n) := by
  unfold Operation.Valid
  infer_instance

def candidate (s : View) (p : Nat) (a : Site) : Option Binding := do
  let slot := dest s.obj (p+a.field)
  let r ← s.rows.find? (·.offset == slot)
  if r.index == 0 then return .owned (PrivateTls.offset s r)
  let d ← s.obj.raw[r.index]?
  let make := if r.kind == 6 then Binding.address else Binding.symbol
  return make d.name (s.obj.size r.index)

def operations (s : View) (p n : Nat) :=
  let ops := (sites s p n).filterMap fun a => (candidate s p a).map (Operation.mk a)
  ops.filter fun a => decide (a.Valid s p n)

def Operation.key (a : Operation) :=
  (a.site.start,a.site.stop,a.site.code.form,a.target)

def requests (s : View) (p n : Nat) :=
  ((operations s p n).map Operation.key,traps s p n)

def Operation.covers (a : Operation) (i : Nat) :=
  a.site.start ≤ i && i < a.site.stop

@[macro_inline] def access (s : View) (p n : Nat) : Nat → Option Operation :=
  let ops := operations s p n
  fun i => ops.find? (·.covers i)

@[macro_inline] def plain (s : View) (p n : Nat) : Nat → Nat ⊕ Trap :=
  let edge := trap s p n
  fun i => match edge i with
  | some t => .inr t
  | none => .inl (initial s.obj (p+i))

abbrev Token := (Nat ⊕ Trap) ⊕ (Nat × Nat × PrivateTls.Form × Binding)

@[macro_inline] def token (s : View) (p n : Nat) : Nat → Token :=
  let atByte := access s p n
  let other := plain s p n
  fun i => match atByte i with
  | none => .inl (other i)
  | some a => .inr a.key

def body (s : View) (p n : Nat) := (List.range n).map (token s p n)

end Routines
end LinkReference.Dynamic.RuntimeCompare.Application
