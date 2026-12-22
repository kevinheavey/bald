import LinkReferenceDynamicInput
import LinkReferenceDynamicLea

/-! A direct reference to a non-preemptible IFUNC still needs the
loader to call the resolver. Share a GOT word across address loads
and branches. A PLT32 call reaches that word through a tail jump. -/
namespace LinkReference.Dynamic.Batch.Indirect

inductive Use where
  | pointer (slot : ResolverSlot)
  | branch (field resolver : Nat)
  | got (field resolver : Nat) (operand : GotOperand) (rewrite : Bool)

def Use.load : Use → Option Access
  | .got field _ operand true => some ⟨field,0,operand⟩
  | _ => none

def Use.target : Use → Option Nat
  | .branch _ r | .got _ r .. => some r
  | .pointer _ => none

def Use.stub : Use → Option Nat
  | .branch _ r => some r
  | _ => none

def Use.pointerSlot : Use → Option ResolverSlot
  | .pointer x => some x
  | _ => none

structure Layout where
  pieces : List Piece
  direct : List Direct
  resolvers : Resolvers

def append (code : List Nat) (p : Piece) :=
  if p.label != ".text" || code.isEmpty then p else
    {p with content := p.content ++ code, sec := {p.sec with size := p.sec.size + code.length}}

def install (pieces : List Piece) (fixups : Fixups) (uses : List Use) : Layout :=
  let targets := (uses.filterMap Use.target).eraseDups
  let branches := (uses.filterMap Use.stub).eraseDups
  let start := ((pieces.find? (·.label == ".text")).map (·.content.length)).getD 0
  let stub := fun r => start + 6*branches.idxOf r
  let slot := fun r => ResolverSlot.mk ".got"
    (8*(fixups.slots.length+fixups.anchors.length+targets.idxOf r)) r
  let code := branches.flatMap fun _ => [0xff,0x25,0,0,0,0]
  let calls := uses.filterMap fun u => match u with
    | .branch p r => some (p,stub r)
    | _ => none
  let accesses := (uses.filterMap fun u => match u with
    | .got p r op _ => some (ResolverAccess.mk p op (slot r))
    | _ => none) ++ branches.map fun r => ⟨stub r+2,.jump,slot r⟩
  let direct := calls.map (fun (p,q) => Direct.mk ".text" p ".text" q (-4) true) ++
    accesses.map fun a => ⟨".text",a.field,".got",a.slot.offset,-(a.operand.width : Int),false⟩
  let slots := targets.map slot ++ uses.filterMap Use.pointerSlot
  ⟨pieces.map (append code) ++ fixups.got targets.length,direct,⟨slots,accesses,calls⟩⟩

end LinkReference.Dynamic.Batch.Indirect
