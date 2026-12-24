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

inductive GotOperand where
  | call
  | jump
  | compareImm (byte : Nat)
  | compare (rex modrm : Nat)
  | load (rex modrm : Nat)
  | conditional (rex modrm : Nat) (whenZero : Bool)
  deriving DecidableEq

def GotOperand.opcode : GotOperand → List Nat
  | .call => [0xff,0x15]
  | .jump => [0xff,0x25]
  | .compareImm _ => [0x48,0x83,0x3d]
  | .compare rex modrm => [rex,0x3b,modrm]
  | .load rex modrm => [rex,0x8b,modrm]
  | .conditional rex modrm zero => [rex,0x0f,if zero then 0x44 else 0x45,modrm]

/-- CMPQ has a trailing imm8. Its RIP base and ELF addend must
include that byte, even though the linker only patches disp32. -/
def GotOperand.trailing : GotOperand → List Nat
  | .compareImm byte => [byte]
  | _ => []

def GotOperand.width (op : GotOperand) := 4+op.trailing.length

def GotOperand.Intact (op : GotOperand) (b : ByteArray) (p : Nat) :=
  Relr.Store.read (bytes b) (p-op.opcode.length) op.opcode.length = op.opcode ∧
  Relr.Store.read (bytes b) (p+4) op.trailing.length = op.trailing

instance (op b p) : Decidable (GotOperand.Intact op b p) := by
  unfold GotOperand.Intact
  infer_instance

def gotKind (k : Nat) := k == 9 || k == 41 || k == 42

/-- Keep the register encoded by MOV or CMP. Indirect CALL and JMP use the
same slot as MOV but have distinct group-five ModR/M extensions.
GOTPCRELX permits relaxation. The dynamic writer retains indirection. -/
def gotOperand (b : ByteArray) (s : Objects.Section) (row : Nat) : Except String GotOperand := do
  let k := number b (row+8) 4
  let off := number b row 8
  let p := s.start+off
  need (gotKind k && off ≥ 2 && off+4 ≤ s.size && number b p 4 == 0) "invalid GOTPCREL field"
  let addend := number b (row+16) 8
  if k == 9 && off ≥ 3 && off+5 ≤ s.size && addend == 2^64-5 then
    let op := GotOperand.compareImm (bytes b (p+4))
    need (decide (op.Intact b p)) "invalid GOTPCREL compare"
    return op
  need (addend == 2^64-4) "invalid GOTPCREL addend"
  if k != 42 && number b (p-2) 2 == 0x15ff then return .call
  if k != 42 && number b (p-2) 2 == 0x25ff then return .jump
  let modrm := bytes b (p-1)
  let opcode := bytes b (p-2)
  -- Clang can choose between two type_info addresses using
  -- CMOVE or CMOVNE. Only the plain GOTPCREL form is nonrelaxable.
  if k == 9 && off ≥ 4 && bytes b (p-3) == 0x0f && (opcode == 0x44 || opcode == 0x45) then
    let prefixByte := bytes b (p-4)
    need ([0x48,0x4c].contains prefixByte && modrm &&& 0xc7 == 5)
      "invalid conditional GOT load"
    return .conditional prefixByte modrm (opcode == 0x44)
  let rex := bytes b (p-3)
  need (k != 41 && off ≥ 3 && [0x48,0x4c].contains rex && [0x8b,0x3b].contains opcode &&
    modrm &&& 0xc7 == 5) "invalid GOTPCREL instruction"
  return if opcode == 0x3b then .compare rex modrm else .load rex modrm

structure LocalPointer where
  source : String
  offset : Nat
  label : String
  addend : Nat

def LocalPointer.value (p : LocalPointer) (m : Map) := addr m p.label + p.addend

def LocalPointer.site (p : LocalPointer) (m : Map) := addr m p.source + p.offset

/-- The low address bit distinguishes a bitmap from an address.
Odd sites keep their explicit RELA addend. -/
def packedAt (enabled : Bool) (site : Nat) := enabled && site % 2 == 0

def rebaseRequest (o : Relr.Dynamic.Dso) (site value : Nat) : Relr.Dynamic.Request :=
  ⟨site,if packedAt (o.dir.ts.lookup 36).isSome site then .relr value else .relative value⟩

structure Access where
  offset : Nat
  sym : Nat
  operand : GotOperand
  deriving DecidableEq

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

def indirectAt (m : Map) (slots : List Nat) (r : Access) :=
  addr m ".got" + 8*slots.idxOf r.sym

def fixedAt (m : Map) (n : Nat) (anchors : List Anchor) (r : FixedAccess) :=
  addr m ".got" + 8*(n+anchors.idxOf r.anchor)

def target (x : Fixups) (m : Map) (r : Access) :=
  addr m ".got" + 8*x.slots.idxOf r.sym

def fixedTarget (x : Fixups) (m : Map) (r : FixedAccess) :=
  addr m ".got" + 8*(x.slots.length+x.anchors.idxOf r.anchor)

def fields (x : Fixups) (m : Map) : List Field :=
  x.indirect.map (fun r =>
    let p := addr m ".text"+r.offset
    Field.mk .pc32 p p (x.target m r) (-(r.operand.width : Int))) ++
  x.fixed.map fun r =>
    let p := addr m ".text"+r.offset
    ⟨.pc32,p,p,x.fixedTarget m r,-(r.operand.width : Int)⟩

def cachedFields (x : Fixups) (m : Map) : List Field :=
  let slots := x.slots
  let anchors := x.anchors
  x.indirect.map (fun r =>
    let p := addr m ".text"+r.offset
    Field.mk .pc32 p p (indirectAt m slots r) (-(r.operand.width : Int))) ++
  x.fixed.map fun r =>
    let p := addr m ".text"+r.offset
    ⟨.pc32,p,p,fixedAt m slots.length anchors r,-(r.operand.width : Int)⟩

@[csimp] theorem fields_eq : fields = cachedFields := rfl

end Fixups

end LinkReference.Dynamic
