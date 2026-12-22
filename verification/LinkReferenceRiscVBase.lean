import LinkReferenceRiscVImplicit
import LinkReferenceRiscVArithmetic

/-! RISC-V zero-page and global-pointer relaxation. Remove an upper
instruction only for a group of hinted consumers ending in an
instruction that overwrites the scratch register. Stack saves and integer arithmetic
between the fields must not depend on that register. -/
namespace LinkReference.RiscV
open Arch LinkObjects LinkResolve LinkPlan Relr.Elf

def gpKey := key (LinkReserved.ascii "__global_pointer$")

def gpAddress (j : Job) (l : Layout) : Option Nat := do
  let d ← lookup j.source.input gpKey
  guard (j.absoluteIds.contains d.sectionId ||
    (j.parts.any (·.block.id == d.sectionId) && l.any (·.id == d.sectionId)))
  return target l d

/-- Prefer x0. gp is an opt-in ABI assumption and must have a live
definition. Test the displacement after every change of placement. -/
def baseChoice (allowGP : Bool) (j : Job) (l : Layout) (dest : Int) : Option (Nat × Int) := do
  let x := LinkLayout.signed64 dest
  if decide (-2048 ≤ x ∧ x < 2048) then return (0,x)
  guard allowGP
  let delta := LinkLayout.signed64 (dest - ↑(← gpAddress j l))
  guard (decide (-2048 ≤ delta ∧ delta < 2048))
  return (3,delta)

private def matchesHigh (find : Nat → Option Defn) (hi lo : Fixup) :=
  (lo.code == 24 || lo.code == 25) && (lo.key.bind find).any fun d =>
    d.sectionId == hi.owner && d.value == hi.offset

def anchored (j : Job) (hi lo : Fixup) :=
  matchesHigh (lookup j.source.input) hi lo

/-- Reuse the surviving definition index for a full scan of low
relocations. The specification still uses ordinary symbol lookup. -/
def anchoredRows (j : Job) (rs : List Fixup) (hi : Fixup) :=
  rs.filter (anchored j hi)

private def indexedRows (j : Job) (rs : List Fixup) (hi : Fixup) :=
  let index := winners j.source.input
  rs.filter (matchesHigh index.find hi)

@[csimp] theorem anchoredRows_indexed : anchoredRows = indexedRows := rfl

def partner (j : Job) (hi lo : Fixup) :=
  if hi.code == 23 then anchored j hi lo && lo.addend == 0
  else (lo.code == 27 || lo.code == 28) && hi.key == lo.key && hi.addend == lo.addend

def isStore (code : Nat) := code == 25 || code == 28

/-- The checked SET/SUB operands of a CFA advance measure a code
interval. They move with the labels and do not take their addresses.
Keep FDE ranges and identical relocation types in other sections. -/
def frameAdvance (j : Job) (r : Fixup) :=
  ((r.code == 53 && r.more.map Term.code == [52]) ||
    (54 ≤ r.code && r.code ≤ 56 && r.more.map Term.code == [r.code-17])) &&
    j.parts.any fun p => p.block.id == r.owner && partPermissions p == 4 && isUnwind p.name

def incoming (j : Job) (rs : List Fixup) :=
  (rs.filter fun r => !frameAdvance j r).flatMap Fixup.terms

def refersTo (j : Job) (ts : List Term) (test : Term → Defn → Bool) :=
  ts.any fun t => (t.winner j).any (test t)

private def indexedReferences (j : Job) (ts : List Term) (test : Term → Defn → Bool) :=
  let index := winners j.source.input
  ts.any fun t => ((t.operand.map Ref.key).bind index.find).any (test t)

@[csimp] theorem refersTo_indexed : refersTo = indexedReferences := rfl

/-- A separate entry into a low instruction can supply a different
register value. Check the entry, function definitions and all live
operands, including section symbols with an explicit addend. For a
GOT32_PCREL operand, A displaces the slot, not the pointer in it. -/
def alternateEntry (j : Job) (rs : List Fixup) (owner off : Nat) (width := 4) : Bool :=
  let inside := fun id (v : Int) => id == owner && decide (↑off ≤ v ∧ v < ↑off + ↑width)
  inside j.start.sectionId j.start.value ||
    (j.source.input.regular.any fun o => o.defs.any fun d =>
      d.kind == 2 && inside d.sectionId d.value) ||
    refersTo j (incoming j rs) fun t d =>
      inside d.sectionId (↑d.value + if t.code == 41 then 0 else t.addend)

/-- GCC can schedule saves of ra and callee-saved registers after
a LUI and before the matching ADDI. SW, SD, C.SWSP and C.SDSP all
leave the integer registers unchanged. Neither the base nor the
stored value may depend on the upper instruction. -/
def stackSave (compressed : Bool) (rd inst : Nat) :=
  rd != 2 && ((inst % 128 == 0x23 && inst / 32768 % 32 == 2 &&
    (inst / 4096 % 8 == 2 || inst / 4096 % 8 == 3) && inst / 1048576 % 32 != rd) ||
    (compressed && inst % 4 == 2 && (inst / 8192 % 8 == 6 || inst / 8192 % 8 == 7) &&
      inst / 4 % 32 != rd))

def independent (j : Job) (rs : List Fixup) (hi : Fixup) (off inst : Nat) :=
  stackSave (hi.flags % 2 == 1) (hi.original / 128 % 32) inst &&
    !alternateEntry j rs hi.owner off

def gap (j : Job) (rs : List Fixup) (hi : Fixup) (off inst : Nat) :=
  independent j rs hi off inst ||
    (Arithmetic.independent (hi.flags % 2 == 1) (hi.original / 128 % 32) inst &&
      !alternateEntry j rs hi.owner off)

private def independentOnly (j : Job) (rs : List Fixup) (hi : Fixup) (start stop : Nat) : Bool :=
  start == stop || (j.parts.find? (·.block.id == hi.owner)).any fun p =>
    Stream.scan p rs start stop (fun _ => false) (gap j rs hi)

/-- Intervening instructions must pass the register and entry checks.
A store cannot use the high register as the value being stored.
PC-relative lows naming the same anchor must all participate. -/
private def matchingLows (j : Job) (rs : List Fixup) (hi : Fixup) : Option (List Nat) := do
  let rd := hi.original / 128 % 32
  guard (hi.relax && rd != 0 && rd != 3 && hi.width == 4 &&
    ((hi.winner j).isSome || hi.operand.any Ref.weak) &&
    ((hi.code == 23 && hi.original % 128 == 0x17) || (hi.code == 26 && hi.original % 128 == 0x37)))
  let follows := rs.filter fun r => r.owner == hi.owner && r.offset > hi.offset
  let mut next := hi.offset + 4
  let mut offsets := []
  let mut closed := false
  for lo in follows.mergeSort (fun a b => a.offset ≤ b.offset) do
    let inst := lo.original
    let op := inst % 128
    let sub := inst / 4096 % 8
    guard (lo.relax && lo.width == 4 && partner j hi lo &&
      inst / 32768 % 32 == rd && independentOnly j rs hi next lo.offset)
    next := lo.offset + 4
    offsets := lo.offset :: offsets
    if isStore lo.code then
      guard (op == 0x23 && sub < 4 && inst / 2^20 % 32 != rd)
    else
      guard ((op == 3 && sub < 7) || ((op == 0x13 || op == 0x1b) && sub == 0))
      let dest := inst / 128 % 32
      guard (dest != 3)
      if dest == rd then
        closed := true
        break
  guard (closed && !Implicit.targeted j rs hi.owner (hi.offset+4) next)
  if hi.code == 23 then
    guard (rs.all fun lo => !anchored j hi lo ||
      (lo.owner == hi.owner && offsets.contains lo.offset))
  return offsets

def consumers (j : Job) (rs : List Fixup) (hi : Fixup) : Option (List Nat) :=
  (matchingLows j rs hi).filter fun lows =>
    lows.all fun off => !alternateEntry j rs hi.owner off

def rebased (inst : Nat) (store : Bool) (reg : Nat) (delta : Int) : ResultOf Nat := do
  need ((reg == 0 || reg == 3) && decide (-2048 ≤ delta ∧ delta < 2048))
    "RISC-V base displacement out of range"
  let updated := inst / 2^20 * 2^20 + reg * 32768 + inst % 32768
  lower updated store delta

def relative (j : Job) (l : Layout) (r : Fixup) (t : Term) (gp : Bool) : ResultOf Nat := do
  let some (reg,delta) := baseChoice gp j l (t.destination j l)
    | throw "RISC-V removed high part no longer in range"
  rebased r.original (isStore r.code) reg delta

end LinkReference.RiscV
