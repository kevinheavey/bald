import LinkReferenceDynamicVersions
import LinkReferenceUnwind
import DynPltX86Image

/-! Shared x86-64 GOT and RELATIVE fixups for ordinary dynamic objects
and language runtime startup. Distinct operand forms can refer to the
same dynamic symbol, so allocate by dynamic symbol index. -/
namespace LinkReference.Dynamic
open Relr.Elf
open Relr.Dynamic.PltX86 (disp fits)
open LinkLayout (Field)

structure Piece where
  label : String
  sec : Objects.Section
  align : Nat
  content : List Nat

/-- A symbolic ELF64 Rela in a known contribution. The final address
is assigned by the same pass that places its destination section. -/
structure Rela where
  label : String
  offset : Nat
  kind : Nat
  sym : Nat
  addend : Nat
  deriving DecidableEq

inductive GotOperand where
  | call
  | jump
  | load (rex modrm : Nat)

def GotOperand.opcode : GotOperand → List Nat
  | .call => [0xff,0x15]
  | .jump => [0xff,0x25]
  | .load rex modrm => [rex,0x8b,modrm]

def gotKind (k : Nat) := k == 9 || k == 41 || k == 42

/-- Keep the register encoded by MOV. Indirect CALL and JMP use the
same slot as MOV but have distinct group-five ModR/M extensions.
GOTPCRELX permits relaxation. The dynamic writer retains indirection. -/
def gotOperand (b : ByteArray) (s : Objects.Section) (row : Nat) : Except String GotOperand := do
  let k := number b (row+8) 4
  let off := number b row 8
  let p := s.start+off
  need (gotKind k && off ≥ 2 && off+4 ≤ s.size && number b (row+16) 8 == 2^64-4 &&
    number b p 4 == 0) "invalid GOTPCREL field"
  if k != 42 && number b (p-2) 2 == 0x15ff then return .call
  if k != 42 && number b (p-2) 2 == 0x25ff then return .jump
  let rex := bytes b (p-3)
  let modrm := bytes b (p-1)
  need (k != 41 && off ≥ 3 && [0x48,0x4c].contains rex && bytes b (p-2) == 0x8b &&
    modrm &&& 0xc7 == 5) "invalid GOTPCREL instruction"
  return .load rex modrm

def GotOperand.branch : GotOperand → Bool
  | .load .. => false
  | .call | .jump => true

structure LocalPointer where
  offset : Nat
  label : String
  addend : Nat

def LocalPointer.value (p : LocalPointer) (m : Map) := addr m p.label + p.addend

structure Access where
  offset : Nat
  sym : Nat
  operand : GotOperand

structure Anchor where
  label : String
  offset : Nat
  deriving DecidableEq

def Anchor.address (t : Anchor) (m : Map) := addr m t.label+t.offset

structure FixedAccess where
  offset : Nat
  anchor : Anchor
  operand : GotOperand

structure Fixups where
  indirect : List Access
  locals : List LocalPointer
  fixed : List FixedAccess

namespace Fixups

def slots (x : Fixups) := (x.indirect.map Access.sym).eraseDups

def anchors (x : Fixups) := (x.fixed.map FixedAccess.anchor).eraseDups

def got (x : Fixups) : List Piece :=
  if x.slots.isEmpty && x.anchors.isEmpty then [] else
    let n := 8*(x.slots.length+x.anchors.length)
    [⟨".got",⟨0,1,3,0,n,0,0,0⟩,8,List.replicate n 0⟩]

def target (x : Fixups) (m : Map) (r : Access) :=
  addr m ".got" + 8*x.slots.idxOf r.sym

def fixedTarget (x : Fixups) (m : Map) (r : FixedAccess) :=
  addr m ".got" + 8*(x.slots.length+x.anchors.idxOf r.anchor)

def relas (x : Fixups) (m : Map) :=
  x.slots.indexed.map (fun (i,sym) => Rela.mk ".got" (8*i) 6 sym 0) ++
    x.locals.map (fun p => Rela.mk ".data" p.offset 8 0 (p.value m)) ++
    x.anchors.indexed.map fun (i,a) => Rela.mk ".got" (8*(x.slots.length+i)) 8 0 (a.address m)

def requests (x : Fixups) (m : Map) (o : Relr.Dynamic.Dso) :
    List (Option Relr.Dynamic.Request) :=
  x.slots.indexed.map (fun (i,sym) =>
    o.symbols[sym]?.map fun s => ⟨addr m ".got"+8*i,.glob s⟩) ++
    (x.locals.map (fun p => some ⟨addr m ".data"+p.offset,.relative (p.value m)⟩) ++
      x.anchors.indexed.map fun (i,a) =>
        some ⟨addr m ".got"+8*(x.slots.length+i),.relative (a.address m)⟩)

def fields (x : Fixups) (m : Map) : List Field :=
  x.indirect.map (fun r =>
    let p := addr m ".text"+r.offset
    Field.mk .pc32 p p (x.target m r) (-4)) ++
  x.fixed.map fun r =>
    let p := addr m ".text"+r.offset
    ⟨.pc32,p,p,x.fixedTarget m r,-4⟩

def opcodes (x : Fixups) (base : Nat) : List Field :=
  let ops := x.indirect.map (fun r => (r.offset,r.operand)) ++ x.fixed.map (fun r => (r.offset,r.operand))
  ops.flatMap fun (off,op) =>
    let p := base+off
    (List.range op.opcode.length).map fun i => ⟨.literal,p-(i+1),p-(i+1),0,0⟩

def Installed (x : Fixups) (m : Map) (b : ByteArray) (o : Relr.Dynamic.Dso) :=
  (∀ r ∈ x.indirect,
    let p := addr m ".text"+r.offset
    let dest := x.target m r
    let op := r.operand.opcode
    Relr.Store.read (bytes b) (p-op.length) op.length = op ∧
    fits dest (p+4) ∧ number b p 4 = disp dest (p+4) ∧
    ∃ s ∈ o.symbols[r.sym]?.toList, Relr.Dynamic.Request.mk dest (.glob s) ∈ o.rs) ∧
  (∀ p ∈ x.locals,
    Relr.Dynamic.Request.mk (addr m ".data"+p.offset) (.relative (p.value m)) ∈ o.rs) ∧
  ∀ r ∈ x.fixed,
    let p := addr m ".text"+r.offset
    let dest := x.fixedTarget m r
    let op := r.operand.opcode
    Relr.Store.read (bytes b) (p-op.length) op.length = op ∧
    fits dest (p+4) ∧ number b p 4 = disp dest (p+4) ∧
    Relr.Dynamic.Request.mk dest (.relative (r.anchor.address m)) ∈ o.rs

instance (x : Fixups) (m : Map) (b : ByteArray) (o : Relr.Dynamic.Dso) :
    Decidable (x.Installed m b o) := by
  unfold Installed fits
  infer_instance

end Fixups
end LinkReference.Dynamic
