import LinkReferenceRiscVBase
import LinkReferenceArchDecode

/-! GCC hoists an optional function's LUI into a saved register
before a loop. The matching ADDI can have several predecessors and
need not overwrite the high register. Follow local control flow until
every exit restores that register. -/
namespace LinkReference.RiscV.Flow
open Arch LinkObjects LinkPlan LinkResolve

inductive Action where
  | next
  | low
  | branch (dest : Nat) (conditional : Bool)
  | skip
  | restore
  | ret
  | unknown
  deriving DecidableEq

structure Slot where
  pc : Nat
  width : Nat
  action : Action
  deriving DecidableEq

def Slot.edges (s : Slot) : List Nat :=
  match s.action with
  | .skip => [s.pc+s.width,s.pc+s.width+4]
  | .next | .low => [s.pc+s.width]
  | .branch d c => if c then [d,s.pc+s.width] else [d]
  | _ => []

def register (hi : Fixup) := hi.original / 128 % 32

def hoisted (j : Job) (hi : Fixup) :=
  let rd := register hi
  hi.code == 26 && hi.width == 4 && hi.relax && hi.original % 128 == 0x37 &&
    hi.operand.any Ref.weak && (hi.winner j).isNone && hi.addend == 0 &&
    (rd == 8 || rd == 9 || (18 ≤ rd && rd ≤ 27))

/-- A load from the stack into the high register ends its lifetime.
Other stack restores can precede it. A return is a barrier to
fallthrough, but must not run while the high value is live. -/
def literal (hi : Fixup) (w : Nat) : Action := Id.run do
  let rd := register hi
  let c := hi.flags % 2 == 1
  if Arithmetic.independent c rd w || stackSave c rd w then return .next
  if w == 0x8067 || (c && w % 65536 == 0x8082) then return .ret
  if w &&& 0xff07f == 0x13003 || (c && w &&& 0xe003 == 0x6002) then
    let d := w / 128 % 32
    if d == rd then return .restore
    if d != 0 && d != 2 && d != 3 then return .next
  return .unknown

private def transfer (j : Job) (hi r : Fixup) : Option (Nat × Bool) := do
  let rd := register hi
  let w := r.original
  let dest ← r.winner j
  guard (dest.sectionId == hi.owner)
  if r.code == 16 && r.width == 4 && w % 128 == 0x63 &&
      w / 32768 % 32 != rd && w / 2^20 % 32 != rd then return (dest.value,true)
  if r.code == 17 && r.width == 4 && w % 4096 == 0x6f then return (dest.value,false)
  if r.width == 2 && r.flags % 2 == 1 then
    if r.code == 44 && w % 4 == 1 && w / 8192 ≥ 6 && 8 + w / 128 % 8 != rd then
      return (dest.value,true)
    if r.code == 45 && w &&& 0xe003 == 0xa001 then return (dest.value,false)
  none

/-- Use only direct local transfers with independent comparison
registers. An optional call references the same missing function and
uses ra in both words. Check its continuation even when unreachable. -/
def field (j : Job) (hi r : Fixup) : Action :=
  let w := r.original
  let d := w / 128 % 32
  let rd := register hi
  let weak := r.key == hi.key && r.operand.any Ref.weak
  if !r.more.isEmpty || r.addend != 0 then .unknown
  else if weak && r.code == 27 && r.relax && r.width == 4 && w &&& 0x707f == 0x13 &&
      w / 32768 % 32 == rd && d != 0 && d != 3 && d != rd then .low
  else if weak && (r.code == 18 || r.code == 19) && r.width == 8 && w % 4096 == 0x97 &&
      w / 2^32 % 2^20 == 0x80e7 then .next
  else match transfer j hi r with
    | some (d,c) => .branch d c
    | none => .unknown

/-- LLVM can invert a condition over a relocated JAL. Account for
both successors. The fixed displacement also pins the jump's width. -/
def skip (rs : List Fixup) (hi : Fixup) (pc w : Nat) :=
  let rd := register hi
  let c := w % 4 == 1
  let test := if c then
    hi.flags % 2 == 1 && w % 65536 / 8192 ≥ 6 &&
      8 + w / 128 % 8 != rd && cbDelta (w%65536) == 6
  else w % 128 == 0x63 && w / 4096 % 8 != 2 && w / 4096 % 8 != 3 &&
    w / 32768 % 32 != rd && w / 2^20 % 32 != rd && branchDelta w == 8
  test && rs.any fun r => r.owner == hi.owner && r.offset == pc + (if c then 2 else 4) &&
    r.code == 17 && r.width == 4 && r.original % 4096 == 0x6f

/-- Unknown direct control flow in the same function could bypass
the high instruction without an incoming relocation. A return is
the only permitted indirect transfer without a relocation. -/
def plain (w : Nat) :=
  if w % 4 == 3 then
    ![0x17,0x63,0x6f].contains (w%128) && (w%128 != 0x67 || w == 0x8067)
  else
    ![0xa001,0xc001,0xe001].contains (w &&& 0xe003) &&
      (w &&& 0xe07f != 0x8002 || w % 65536 == 0x8082)

def decode (j : Job) (rs : List Fixup) (hi : Fixup) : Option (List Slot) := do
  guard (hoisted j hi)
  let p ← j.parts.find? (·.block.id == hi.owner)
  let f ← j.source.input.regular.findSome? fun o => o.defs.find? fun d =>
    d.sectionId == hi.owner && d.kind == 2 && d.value ≤ hi.offset &&
      hi.offset + 4 < d.value + d.size
  guard (Stream.scan p rs f.value hi.offset (fun _ => true) (fun _ => plain))
  Stream.fold p rs (hi.offset + 4) (f.value + f.size) []
    (fun xs r => some (⟨r.offset,r.width,field j hi r⟩ :: xs))
    (fun xs pc w => do
      let action ← if plain w then some (literal hi w)
        else if skip rs hi pc w then some .skip else none
      return ⟨pc,if w % 4 == 3 then 4 else 2,action⟩ :: xs)

/-- There are at most two successors for each first visit. Recheck
closure separately so that exhaustion never certifies a partial walk. -/
def follow (start : Nat) (slots : List Slot) : Option (List Slot) := do
  let mut pending := [start]
  let mut live : List Slot := []
  for _ in [:2*slots.length+1] do
    let pc::rest := pending | break
    pending := rest
    if live.any (·.pc == pc) then continue
    let s ← slots.find? (·.pc == pc)
    guard (s.action != .ret && s.action != .unknown)
    live := s :: live
    pending := s.edges ++ pending
  guard pending.isEmpty
  return live

def internal (j : Job) (hi : Fixup) (live : List Slot) (r : Fixup) :=
  r.owner == hi.owner && [16,17,44,45].contains r.code && r.more.isEmpty &&
    live.any fun s => s.pc == r.offset && s.width == r.width &&
      s.action == field j hi r && (match s.action with
        | .branch .. => true
        | _ => false)

/-- A fixed transfer in a different function can enter this one
without any relocation. Check the entire contribution, including
backward branches that would move with the low instruction. -/
def fixed (j : Job) (rs : List Fixup) (hi : Fixup) (live : List Slot) :=
  j.parts.all fun p => p.block.id != hi.owner || (Implicit.read p rs).any fun edges =>
    edges.all fun e =>
      (live.all fun s => !decide (↑s.pc ≤ e.target ∧ e.target < ↑s.pc + ↑s.width)) ||
      live.any fun s => s.action == .skip && s.pc == e.start &&
        e.target == ↑(s.pc+s.width+4)

/-- Incoming transfers can originate inside the checked region.
Every fallthrough predecessor is also live, unless the preceding
instruction is an unconditional return. -/
def valid (j : Job) (rs : List Fixup) (hi : Fixup) (slots live : List Slot) :=
  let start := hi.offset+4
  let external := rs.filter fun r => !internal j hi live r
  fixed j rs hi live && (slots.all fun s => s.action != .skip || live.contains s) &&
    (live.any (·.pc == start)) && (live.any (·.action == .restore)) &&
    (live.any (·.action == .low)) && live.all fun s =>
      slots.contains s && s.action != .unknown && s.action != .ret &&
      (s.edges.all fun dest => live.any (·.pc == dest)) &&
      (s.pc == start || slots.any fun prev => prev.pc+prev.width == s.pc &&
        (prev.action == .ret || (live.contains prev && prev.action != .restore))) &&
      !alternateEntry j external hi.owner s.pc s.width

def region (j : Job) (rs : List Fixup) (hi : Fixup) (slots : List Slot) :=
  (follow (hi.offset+4) slots).filter (valid j rs hi slots)

def consumers (j : Job) (rs : List Fixup) (hi : Fixup) : Option (List Nat) := do
  let slots ← decode j rs hi
  let live ← region j rs hi slots
  return (live.filter (·.action == .low)).map Slot.pc

end LinkReference.RiscV.Flow
