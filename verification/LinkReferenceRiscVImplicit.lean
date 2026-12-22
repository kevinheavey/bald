import LinkReferenceArchDecode
import LinkReferenceRiscVStream

/-! Branches and jumps encoded without relocations have no target
operand to rewrite. Growth and shortening must preserve the distance
between the original endpoints, including across alignment padding. -/
namespace LinkReference.RiscV
open Arch LinkObjects LinkPlan

namespace Expand

def displacement (word : Nat) : Option Int := do
  if word % 128 == 0x63 then return branchDelta word
  if word % 128 == 0x6f then return jalDelta word
  guard (word % 4 == 1)
  let half := word % 65536
  if half / 8192 == 5 then return cjDelta half
  if half / 8192 ≥ 6 then return cbDelta half
  none

def unchanged (move : Nat → Nat) (size offset : Nat) (delta : Int) :=
  let dest := (offset : Int) + delta
  decide (0 ≤ dest ∧ dest ≤ ↑size ∧ ↑(move dest.toNat) = ↑(move offset) + delta)

end Expand

namespace Implicit

structure Edge where
  start : Nat
  delta : Int

def Edge.target (e : Edge) := ↑e.start + e.delta

/-- An unpaired AUIPC may refer to either side of an edit. A
contribution with an unknown instruction boundary is also fixed. -/
def read (p : Part) (rs : List Fixup) : Option (List Edge) :=
  Stream.fold p rs 0 p.size [] (fun xs _ => some xs) fun xs pc w => do
    guard (w % 128 != 0x17)
    match Expand.displacement w with
    | none => return xs
    | some d => return ⟨pc,d⟩ :: xs

structure Bounds where
  owner : Nat
  size : Nat
  edges : Option (List Edge)

def bounds (j : Job) (rs : List Fixup) :=
  (j.parts.filter (fun p => partPermissions p == 5 &&
    rs.any fun r => r.owner == p.block.id && (r.relax || r.code == 43))).map fun p =>
      Bounds.mk p.block.id p.size (read p rs)

/-- Every edit keeps or removes bytes. A removal on only one side
of a fixed displacement cannot be offset by a second removal. Also
keep a field if a fixed branch lands in its interior. -/
def Edge.pins (r : Fixup) (e : Edge) :=
  let stop : Int := ↑(r.offset + r.width)
  decide (↑r.offset < e.target ∧ e.target < stop) ||
    (decide (stop ≤ ↑e.start) != decide (stop ≤ e.target))

def blocked (bs : List Bounds) (r : Fixup) :=
  bs.any fun b => b.owner == r.owner && !(b.edges.any fun xs => xs.all fun e => !e.pins r)

/-- Entering a rebased low directly can bypass the instruction that
supplied its original base register. -/
def targeted (j : Job) (rs : List Fixup) (owner start stop : Nat) :=
  j.parts.any fun p => p.block.id == owner && !(read p rs).any fun xs =>
    xs.all fun e => !decide (↑start ≤ e.target ∧ e.target < ↑stop)

end Implicit
end LinkReference.RiscV
