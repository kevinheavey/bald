import LinkReferenceDynamic
import DynRuntimeElf

/-! Decode x86-64 shared-object TLS accesses before assigning any
addresses. Keep the complete instruction footprint and the input
symbol number, including the zero-width TLSDESC_CALL marker. -/
namespace LinkReference.Dynamic.TlsUse
open Relr.Elf Relr.Elf.Objects
open Relr.Dynamic.Runtime (Record record)

inductive Model where
  | gd | ie | desc
  deriving DecidableEq, Repr

structure Slot where
  name : Name
  model : Model
  deriving DecidableEq, Repr

structure Use where
  field : Nat
  symbol : Nat
  slot : Slot
  deriving DecidableEq, Repr

def Slot.width (s : Slot) := if s.model == .ie then 8 else 16

def Use.start (u : Use) := u.field - if u.slot.model == .gd then 4 else 3
def Use.stop (u : Use) := u.field + match u.slot.model with
  | .gd => 12
  | .ie => 4
  | .desc => 6

def Use.input (u : Use) (resolver : Nat) : List Record :=
  match u.slot.model with
  | .gd => [⟨u.field,19,u.symbol,2^64-4,false⟩,⟨u.field+8,4,resolver,2^64-4,false⟩]
  | .ie => [⟨u.field,22,u.symbol,2^64-4,false⟩]
  | .desc => [⟨u.field,34,u.symbol,2^64-4,false⟩,⟨u.field+4,35,u.symbol,0,false⟩]

def instructions (b : ByteArray) (text : Section) (u : Use) :=
  let p := text.start+u.field
  u.stop ≤ text.size && number b p 4 == 0 &&
  match u.slot.model with
  | .gd =>
    -- data16 lea symbol@TLSGD(%rip),%rdi; data16 data16 rex.W call
    u.field ≥ 4 && number b (p-4) 4 == 0x3d8d4866 &&
      number b (p+4) 4 == 0xe8486666 && number b (p+8) 4 == 0
  | .ie =>
    -- mov symbol@GOTTPOFF(%rip),%r64
    u.field ≥ 3 && [0x48,0x4c].contains (bytes b (p-3)) &&
      bytes b (p-2) == 0x8b && bytes b (p-1) &&& 0xc7 == 5
  | .desc =>
    -- lea symbol@TLSDESC(%rip),%rax; call *symbol@TLSCALL(%rax)
    u.field ≥ 3 && number b (p-3) 3 == 0x058d48 && number b (p+4) 2 == 0x10ff

def decode (b : ByteArray) (f : FileInfo) (text : Section) (r : Record) : Except String Use := do
  let some s := f.symbols[r.index]? | throw "bad TLS symbol index"
  need (s.info == 0x16 && s.sect == 0 && s.other == 0 && s.value == 0 && s.size == 0)
    "expected strong TLS import"
  let model ← match r.kind with
    | 19 => pure Model.gd
    | 22 => pure Model.ie
    | 34 => pure Model.desc
    | _ => throw "unsupported TLS access model"
  let u : Use := ⟨r.offset,r.index,⟨s.name,model⟩⟩
  need (instructions b text u) "invalid TLS instruction sequence"
  return u

def rows (b : ByteArray) (t : Section) :=
  (List.range (t.size/24)).map fun i => record b (t.start+24*i) false

/-- Require a one-to-one match against every input row. A GD use
consumes the following PLT32, a descriptor consumes its call marker. -/
def uses (b : ByteArray) (f : FileInfo) (text t : Section) (resolver : Nat) :
    Except String (List Use) := do
  need (t.link == f.table && t.info == text.index && t.stride == 24 && t.size%24 == 0)
    "expected text RELA"
  let rs := rows b t
  let us ← (rs.filter fun r => r.kind != 4 && r.kind != 35).mapM (decode b f text)
  need (!us.isEmpty && rs == us.flatMap (·.input resolver) &&
    (us.any (·.slot.model == .gd)) == (resolver != 0)) "unpaired TLS relocation or wrong addend"
  need (decide (us.Pairwise fun a b => a.stop ≤ b.start ∨ b.stop ≤ a.start))
    "overlapping TLS instructions"
  return us

def names (us : List Use) := (us.map (·.slot.name)).eraseDups
def slots (us : List Use) := (us.map Use.slot).eraseDups
def bytesFor (ss : List Slot) := (ss.map Slot.width).sum
def offsetOf (us : List Use) (s : Slot) := bytesFor ((slots us).take ((slots us).idxOf s))

def Slot.relas (s : Slot) (us : List Use) : List Rela :=
  let i := (names us).idxOf s.name + 1
  let p := offsetOf us s
  match s.model with
  | .gd => [⟨".got",p,16,i,0⟩,⟨".got",p+8,17,i,0⟩]
  | .ie => [⟨".got",p,18,i,0⟩]
  | .desc => [⟨".got",p,36,i,0⟩]

def relocations (us : List Use) := (slots us).flatMap (·.relas us)

def calls (us : List Use) : List Reference :=
  (us.filter (·.slot.model == .gd)).map fun u => ⟨u.field+8,(names us).length+1,".text",2^64-4⟩

def resolverName := ascii "__tls_get_addr"
def loader := ascii "ld-linux-x86-64.so.2"
def service : Import := ⟨resolverName,2,loader,some (ascii "GLIBC_2.3")⟩

def isConsumer (f : FileInfo) :=
  f.symbols.any fun s => s.kind == 6 && s.sect == 0 && s.binding != 0

end LinkReference.Dynamic.TlsUse
