import DynFlowInput
import LinkReferenceDynamicCopy
import LinkReferenceDynamicResolverDemand

/-! Compare mixed publications using addresses recovered independently from
each image. Section names are only coordinates. The corresponding file
mapping, permissions and relocation words come from the loader. -/
namespace LinkReference.Dynamic.Publication.MixedPair
open Relr.Elf Relr.Store Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Flow.Input (Section)
open Relr.Dynamic.Runtime (Entry Record)

def sections (o : Image) := Flow.Input.sections o.src.bytes false

def contains (o : Image) (s : Section) (p n : Nat) :=
  s.addr ≤ p && p+n ≤ s.addr+s.size && Runtime.holds o p n &&
  ((number o.src.bytes (number o.src.bytes 40 8+s.idx*64+8) 8).testBit 1) &&
  (if s.kind == 8 then
    o.dir.ss.any fun h => h.kind == 1 && h.vaddr+h.filesz ≤ p && p+n ≤ h.vaddr+h.memsz
   else Relr.Mapping.mapRange o.dir.ss o.src.bytes.size p n == some (s.off+(p-s.addr)))

def region (o : Image) (p n : Nat) : Except String Section := do
  let [s] := (← sections o).filter fun s => contains o s p n
    | throw "expected one mapped section at relocation or symbol"
  return s

def named (o : Image) (label : String) : Except String Section := do
  let [s] := (← sections o).filter (·.name == ascii label) | throw s!"expected one {label}"
  need (contains o s s.addr s.size) s!"unmapped {label}"
  return s

def code (o : Image) (p n : Nat) : Except String (List Nat) := do
  let some off := Relr.Mapping.mapRange o.dir.ss o.src.bytes.size p n | throw "unmapped code"
  need (Runtime.permission o p n 0 && !Runtime.permission o p n 1) "non-executable or writable code"
  return read (bytes o.src.bytes) off n

inductive Location where
  | zero
  | code (owner : Name) (offset : Nat)
  | data (owner name : Name) (version : Option Name) (offset : Nat)
  | localData (owner sectionName : Name) (offset : Nat)
  deriving DecidableEq, Repr

/-- A pointer into a copied object follows the winning name even when
the executable's BSS order differs. Break alias ties independently of
hash traversal and symbol table order. -/
def enclosing (o : Image) (p : Nat) :=
  ((Runtime.entries [o]).filter fun e =>
    publicRow e.sym && e.raw.info%16 == 1 && e.raw.shndx < 0xff00 &&
    e.raw.value ≤ p && p < e.raw.value+e.size).mergeSort fun a b =>
      decide (a.sym.name < b.sym.name) ||
        (a.sym.name == b.sym.name && decide (a.sym.versionName.getD [] ≤ b.sym.versionName.getD []))

def locate (o : Image) (p : Nat) : Except String Location := do
  let s ← region o p 1
  if Runtime.permission o p 1 0 then
    need (s.name == ascii ".text") "code address outside text"
    let _ ← code o p 1
    return .code o.dir.soname (p-s.addr)
  if let e::_ := enclosing o p then
    return .data o.dir.soname e.sym.name e.sym.versionName (p-e.raw.value)
  return .localData o.dir.soname s.name (p-s.addr)

def address (os : List Image) (p : Nat) : Except String Location := do
  if p == 0 then return .zero
  let [o] := os.filter fun o => o.src.bias ≤ p && Runtime.holds o (p-o.src.bias) 1
    | throw "unmapped or ambiguous address"
  locate o (p-o.src.bias)

inductive Part where
  | byte (b : Nat)
  | pointer (location : Location) (index : Nat)
  deriving DecidableEq, Repr

/-- Normalize a word only if a physical relocation covers all eight
bytes inside the range. Unrelocated bytes are compared literally. -/
def payload (os : List Image) (o : Image) (m : File) (base p n : Nat) :
    Except String (List Part) := do
  let rows := (← Runtime.records o).filter fun r => !r.padding && r.kind != 5
  (List.range n).mapM fun i => do
    match rows.filter fun r => r.offset ≤ p+i && p+i < r.offset+8 with
    | [] => return .byte (m (base+i))
    | [r] =>
      need (p ≤ r.offset && r.offset+8 ≤ p+n) "partial pointer in published data"
      let k := p+i-r.offset
      return .pointer (← address os (peek 8 m (base+i-k))) k
    | _ => throw "ambiguous relocated byte"

structure Row where
  name : Name
  info : Nat
  visibility : Nat
  size : Nat
  version : Option Version
  hidden : Bool
  legacy : Bool
  defined : Bool
  bindLocal : Bool
  position : Option Location
  content : List Part
  align : Nat
  deriving DecidableEq

/-- A native COPY reservation can be less aligned than the reference
writer's conservative gcd(page, st_value). The provider only requires
the alignment guaranteed by its section and the offset within it. -/
def alignment (o : Image) (e : Entry) : Except String Nat := do
  let s ← region o e.raw.value (max 1 e.size)
  let a := max 1 (number o.src.bytes (number o.src.bytes 40 8+s.idx*64+48) 8)
  need (page%a == 0 && s.addr%a == 0) "invalid COPY source alignment"
  return Nat.gcd a (e.raw.value-s.addr)

def row (os : List Image) (o : Image) (m : File) (i : Nat) : Except String Row := do
  let some e := Runtime.atIndex o i | throw "missing dynamic symbol"
  let s := e.sym
  let r := e.raw
  let n := e.size
  let absolute := r.shndx == 0xfff1
  let mut loc := none
  let mut content := []
  let mut align := 1
  if !s.defined || absolute then
    need (r.value == 0) "unexpected absolute or undefined value"
  else
    let a ← region o r.value (max 1 n)
    need (a.idx == r.shndx) "symbol section differs"
    if [2,10].contains (r.info%16) then
      let _ ← code o r.value (max 1 n)
      loc := some (← locate o r.value)
    else
      let copied := (Resolver.Records o).any fun t => t.kind == 5 && t.offset == r.value
      if !copied then
        loc := some (.localData o.dir.soname a.name (r.value-a.addr))
        content ← payload os o m s.addr r.value n
        align ← alignment o e
  return ⟨s.name,r.info,s.visibility,n,o.ver.entries[i]?.join,s.hiddenVersion,
    s.defined && o.ver.legacy.contains i,s.defined,s.bindLocal,loc,content,align⟩

def Options (j : Job) (b : ByteArray) (o : Image) :=
  let ts := o.dir.ts
  o.src.bias = 0 ∧ o.src.machine = 62 ∧ o.src.elfType = 3 ∧
  o.dir.soname = j.soname ∧ o.dir.needed = j.needed ∧
  SearchPath j b o.dir ∧ Lazy.eager policy ts = j.now ∧
  j.output.loader.Matches o.dir j.startup.isSome ∧
  (ts.lookup 4).isSome = (j.output.hashStyle != .gnu) ∧
  (ts.lookup 0x6ffffef5).isSome = (j.output.hashStyle != .sysv) ∧
  ∀ k ∈ [12,13,25,26,32], ts.lookup k = none

instance (j b o) : Decidable (Options j b o) := by unfold Options; infer_instance

def Protects (j : Job) (o : Image) :=
  if j.output.relro then
    ∃ s ∈ o.dir.ss, s.kind = 0x6474e552 ∧ o.dir.ss.filter (·.kind == 0x6474e552) = [s] ∧
      let (a,n) := Lazy.protectedPages o.src.bias s
      a ≤ o.dir.dyn.vaddr ∧ o.dir.dyn.vaddr+o.dir.dyn.memsz ≤ a+n ∧
      ∀ r ∈ Resolver.Records o,
        ((r.kind = 6 ∨ (j.now = true ∧ r.kind = 7)) → a ≤ r.offset ∧ r.offset+8 ≤ a+n) ∧
        (r.kind = 5 → r.offset+o.size r.index ≤ a ∨ a+n ≤ r.offset)
  else ∀ s ∈ o.dir.ss, s.kind ≠ 0x6474e552

instance (j o) : Decidable (Protects j o) := by unfold Protects; infer_instance

end LinkReference.Dynamic.Publication.MixedPair
