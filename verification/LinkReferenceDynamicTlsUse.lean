import LinkReferenceDynamicInput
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

/-- GNU ld can place descriptors in DT_JMPREL. The reference emits
them in DT_RELA. Both contain the same 16-byte request. -/
def RowsAt (m : Model) (p i : Nat) (plt : Bool) (rs : List Record) :=
  match m with
  | .gd => Record.mk p 16 i 0 false ∈ rs ∧ Record.mk (p+8) 17 i 0 false ∈ rs
  | .ie => Record.mk p 18 i 0 false ∈ rs
  | .desc => Record.mk p 36 i 0 plt ∈ rs

abbrev HasRows (m : Model) (p i : Nat) (rs : List Record) := RowsAt m p i false rs

instance (m p i plt rs) : Decidable (RowsAt m p i plt rs) := by
  cases m <;> unfold RowsAt <;> infer_instance

structure Slot where
  name : Name
  model : Model
  deriving DecidableEq, Repr

structure Use where
  field : Nat
  symbol : Nat
  slot : Slot
  before : List Nat := []
  after : List Nat := []
  callKind : Nat := 4
  deriving DecidableEq, Repr

def Slot.width (s : Slot) := if s.model == .ie then 8 else 16

def Use.start (u : Use) := u.field - if u.slot.model == .gd then 4 else 3
def Use.stop (u : Use) := u.field + match u.slot.model with
  | .gd => 12
  | .ie => 4
  | .desc => 6

def viaGot (k : Nat) := k == 9 || k == 41

/-- Retain the second relocation kind, including the difference between
GOTPCREL and GOTPCRELX. The subsequent full row comparison validates
the pair's offsets, symbols, addends and the last row of the table. -/
def primary : List Record → List (Record × Nat)
  | [] => []
  | [r] => [(r,4)]
  | r::next::rs =>
    if r.kind == 19 || r.kind == 20 || r.kind == 34 then
      (r,next.kind) :: primary rs
    else (r,4) :: primary (next::rs)

def Use.input (u : Use) (resolver : Nat) : List Record :=
  match u.slot.model with
  | .gd => [⟨u.field,19,u.symbol,2^64-4,false⟩,⟨u.field+8,u.callKind,resolver,2^64-4,false⟩]
  | .ie => [⟨u.field,22,u.symbol,2^64-4,false⟩]
  | .desc => [⟨u.field,34,u.symbol,2^64-4,false⟩,⟨u.field+4,35,u.symbol,0,false⟩]

def instructions (b : ByteArray) (text : Section) (u : Use) :=
  let p := text.start+u.field
  u.stop ≤ text.size && number b p 4 == 0 &&
  match u.slot.model with
  | .gd =>
    -- Both forms are 16 bytes. The call is either 66 66 48 e8
    -- (PLT32) or 66 48 ff 15 (GOTPCREL or GOTPCRELX).
    u.field ≥ 4 && number b (p-4) 4 == 0x3d8d4866 && number b (p+8) 4 == 0 &&
      ((u.callKind == 4 && number b (p+4) 4 == 0xe8486666) ||
        (viaGot u.callKind && number b (p+4) 4 == 0x15ff4866))
  | .ie =>
    -- MOV or ADD symbol@GOTTPOFF(%rip),%r64
    u.field ≥ 3 && [0x48,0x4c].contains (bytes b (p-3)) &&
      [0x8b,0x03].contains (bytes b (p-2)) && bytes b (p-1) &&& 0xc7 == 5
  | .desc =>
    -- lea symbol@TLSDESC(%rip),%rax; call *symbol@TLSCALL(%rax)
    u.field ≥ 3 && number b (p-3) 3 == 0x058d48 && number b (p+4) 2 == 0x10ff

def decode (b : ByteArray) (f : FileInfo) (text : Section) (r : Record)
    (callKind : Nat) : Except String Use := do
  let some s := f.symbols[r.index]? | throw "bad TLS symbol index"
  need (s.info == 0x16 && s.other == 0 && (s.sect != 0 || (s.value == 0 && s.size == 0)))
    "expected strong default-visible TLS symbol"
  let model ← match r.kind with
    | 19 => pure Model.gd
    | 22 => pure Model.ie
    | 34 => pure Model.desc
    | _ => throw "unsupported TLS access model"
  let u : Use := ⟨r.offset,r.index,⟨s.name,model⟩,[],[],callKind⟩
  need (instructions b text u) "invalid TLS instruction sequence"
  let before := Relr.Store.read (bytes b) (text.start+u.start) (u.field-u.start)
  let n := if model == .gd then 4 else if model == .desc then 2 else 0
  let after := Relr.Store.read (bytes b) (text.start+u.field+4) n
  return {u with before,after}

def rows (b : ByteArray) (t : Section) :=
  (List.range (t.size/24)).map fun i => record b (t.start+24*i) false

/-- Require a one-to-one match against every input row. A GD use
consumes a direct or indirect call and a descriptor its call marker. -/
def uses (b : ByteArray) (f : FileInfo) (text : Section) (rs : List Record) (resolver : Nat) :
    Except String (List Use) := do
  let us ← (primary rs).mapM fun (r,k) => decode b f text r k
  need (!us.isEmpty && rs == us.flatMap (·.input resolver) &&
    (us.any (·.slot.model == .gd)) == (resolver != 0)) "unpaired TLS relocation or wrong addend"
  need (decide (us.Pairwise fun a b => a.stop ≤ b.start ∨ b.stop ≤ a.start))
    "overlapping TLS instructions"
  return us

def names (us : List Use) := (us.map (·.slot.name)).eraseDups
def slots (us : List Use) := (us.map Use.slot).eraseDups
def bytesFor (ss : List Slot) := (ss.map Slot.width).sum
def offsetOf (us : List Use) (s : Slot) := bytesFor ((slots us).take ((slots us).idxOf s))

def resolverName := ascii "__tls_get_addr"
def loader := ascii "ld-linux-x86-64.so.2"
def service : Import := ⟨resolverName,2,loader,some (ascii "GLIBC_2.3")⟩

def indexOf (imports : List Import) (n : Name) := (imports.map Import.name).idxOf n+1

/-- Both imports and preemptible regular definitions use named dynamic
relocations. The symbol writer puts the null entry before these lists. -/
def symbolIndex (j : Job) (n : Name) :=
  ((j.imports.map Import.name) ++ j.exports.map (·.name)).idxOf n + 1

def Slot.relas (s : Slot) (us : List Use) (j : Job) (base : Nat) : List Rela :=
  let i := symbolIndex j s.name
  let p := base + offsetOf us s
  match s.model with
  | .gd => [⟨".got",p,16,i,0⟩,⟨".got",p+8,17,i,0⟩]
  | .ie => [⟨".got",p,18,i,0⟩]
  | .desc => [⟨".got",p,36,i,0⟩]

def first (j : Job) := 8*(j.fixups.slots.length+j.fixups.anchors.length)

def relocations (j : Job) (us : List Use) :=
  (slots us).flatMap (·.relas us j (first j))

def Use.call (u : Use) (helper : Nat) : Reference := ⟨u.field+8,helper,".text",2^64-4⟩

def Use.access (u : Use) (helper : Nat) : Access := ⟨u.field+8,helper,.call⟩

def isConsumer (f : FileInfo) :=
  f.symbols.any fun s => s.kind == 6 && s.sect == 0 && s.binding != 0

/-- Both a public definition in a shared object and a declaration in
another input can refer to the same interposable TLS symbol. A PIE's
own TLS definitions stay in the executable TLS pass. -/
def selected (b : ByteArray) (f : FileInfo) (imports : List Import)
    (defs : List Export) (p : Nat) : Bool :=
  f.symbols[number b (p+12) 4]?.any fun s =>
    (s.sect == 0 && s.name == resolverName) ||
      (s.kind == 6 && ((s.sect == 0 && imports.any (fun i => i.kind == 6 && i.name == s.name)) ||
        defs.any fun d => d.kind == 6 && d.name == s.name))

def separate (b : ByteArray) (f : FileInfo) (text : Section) (imports : List Import)
    (defs : List Export) (ps : List Nat) : Except String (List Use × List Nat) := do
  if !(imports.any (·.kind == 6) || defs.any (·.kind == 6)) then return ([],ps)
  let (tls,rest) := ps.partition (selected b f imports defs)
  if tls.isEmpty then return ([],rest)
  need (text.kind == 1 && text.flags &&& 7 == 6) "expected TLS access in code"
  let rs := tls.map fun p => record b p false
  let gd := rs.any (·.kind == 19)
  let syms := f.symbols.toList
  let helper := syms.findIdx fun s => s.name == resolverName && s.sect == 0 &&
    s.binding == 1 && (s.kind == 0 || s.kind == 2)
  need (!gd || (helper < syms.length && imports.contains service)) "missing TLS resolver"
  let us ← uses b f text rs (if gd then helper else 0)
  return (us,rest)

end LinkReference.Dynamic.TlsUse
