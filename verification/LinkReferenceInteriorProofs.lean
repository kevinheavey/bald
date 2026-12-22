import LinkReferenceAArch64
import LinkReferenceAArch64Interior
import LinkReferenceRiscVInterior
import LinkReferenceArchProofs

/-! The local branch distance is independent of the section size.
Both targets preserve raw displacements on the same side of a cut. -/
namespace LinkReference

theorem Arch.Interior.Gap.distance (g : Arch.Interior.Gap) (id a b : Nat)
    (same : g.cut ≤ a ↔ g.cut ≤ b) :
    (g.move id a : Int) - g.move id b = (a : Int) - b := by
  simp only [Arch.Interior.Gap.move,same]
  split <;> omega

/-- An unrelocated branch accepted at the cut has exactly the
same displacement after the reservation. -/
theorem Arch.Interior.fixed_delta {size cut pc delta} (n owner : Nat)
    (ok : Arch.Interior.fixedDelta size cut pc delta) :
    let g : Arch.Interior.Gap := ⟨owner,cut,n⟩
    ↑(g.move owner pc) + delta = (g.move owner (↑pc + delta).toNat : Int) := by
  simp [Arch.Interior.fixedDelta] at ok
  simp only [Arch.Interior.Gap.move,beq_self_eq_true,Bool.true_and,decide_eq_true_eq]
  split <;> split <;> omega

namespace AArch64.Interior

theorem nearby (cut n : Nat) (aligned : cut%4 = 0) (room : 32 ≤ n)
    (multiple : n%8 = 0) (jump : Bool) :
    let pc := cut+n
    let stop := pc/8*8
    let a := island (leadingStart stop jump) true jump
    cut+4 ≤ a.first ∧ a.stop ≤ pc ∧ a.offset % 4 = 0 ∧ pc - a.offset ≤ 20 := by
  cases jump <;> simp [island,leadingStart,Island.stop] <;> omega

theorem earlier_reach (cut site n limit : Nat) (aligned : cut%8 = 0) (room : 32 ≤ n)
    (multiple : n%8 = 0) (jump : Bool) (before : cut ≤ site) (reach : site+16 ≤ cut+limit) :
    let stop := (cut+n)/8*8
    let a := island (leadingStart stop jump) true jump
    cut+4 ≤ a.first ∧ a.stop ≤ site+n ∧ a.offset % 4 = 0 ∧ site+n - a.offset ≤ limit := by
  cases jump <;> simp [island,leadingStart,Island.stop] <;> omega

theorem sequential {n inst : Nat} (cut : Nat) (ok : branch 5 n = .ok inst) :
    inst / 67108864 = 5 ∧ (cut : Int) + branchDelta inst = ↑(cut+n) := by
  obtain ⟨opcode,delta⟩ := branch_read ok
  exact ⟨opcode,by omega⟩

open Arch LinkObjects LinkPlan LinkResolve Relr.Elf

/-- Exercise the actual planner and instruction encoder without
materializing the unused bytes of a multi-gigabyte contribution.
Both the leading and trailing areas are beyond unconditional B range. -/
private def extreme (side : Nat) (crossing : Bool) : ResultOf Unit := do
  let opt : LinkOptions := {}
  let entry : Defn := ⟨key opt.start.bytes,1,side,1,12,2,none⟩
  let dest : Defn := ⟨key (LinkReserved.ascii "finish"),2,0,1,8,2,none⟩
  let obj := {opt.command with defs := [entry,dest], fileSlot := some 0}
  -- The raw B at side+8 targets side-32752. Keeping them together
  -- forces the TBNZ to its most negative signed displacement.
  let code := if crossing then [word 1 (side+8) 0x17ffe002] else []
  let part := fun id n sites => Part.mk ⟨obj,id,sites,false,false,[],none⟩ n 6 false
    (LinkReserved.ascii ".text") 8 [] 0 [] false none
  let j ← selectParts false opt .reference ⟨[obj],[],.lazy⟩
    [part 1 (side*2+16) code,part 2 8 []] []
  let r : Fixup := {
    owner := 1, offset := if crossing then side else side+4, code := 279, original := 0x37080000,
    operand := some ⟨dest.key,false⟩, addend := 0, width := 4, relax := true}
  let p : InputPlan := ⟨{backend with extend := control}, j, [r], []⟩
  need (!inRange (r.destination j - r.place j) && !(Dispatch.prepare p).isOk)
    "expected distant dispatcher"
  if crossing then
    -- A second raw edge extends beyond the last reachable cut.
    -- Also reject an unknown ADRP consumer and a B leaving the input.
    for (off,w) in [(side+12,0x17ffdfff),(side+12,0x90000000),(0,0x17ffffff)] do
      let bad ← install j [word 1 off w]
      need (!(prepare {p with job := bad}).isOk) "accepted unsafe cut"
  let plan ← prepare p
  let out ← plan.finish
  let some e := plan.rows.head? | throw "missing branch"
  let some stop := e.leadingEnd | throw "missing reservation"
  let some a := out.parts.find? (·.block.id == 1) | throw "missing caller"
  let some b := a.block.sites.find? (·.offset == e.offset) | throw "missing TBNZ"
  let cut := if crossing then side-32752 else r.offset
  let delta : Int := if crossing then -32768 else -20
  need (e.offset == r.offset+32 && scaledDelta b.addend.toNat 14 == delta) "incorrect local hop"
  let atWord := fun off w => a.block.sites.any fun s =>
    s.offset == off && s.kind == .abs32 && s.addend == w
  if crossing then need (atWord (side+40) 0x17ffe002) "lost fixed B"
  need (atWord cut 0x14000008 && atWord (stop-16) 0x58000050 &&
    atWord (stop-12) 0xd61f0200) "incorrect guard or literal transfer"
  need (a.block.sites.any fun s => s.offset == stop-8 && s.kind == .abs64 &&
    s.key == some dest.key && s.addend == 0) "incorrect pointer"

#guard [2^27,2^28,2^32,2^38].all fun n => (extreme n false).isOk && (extreme n true).isOk

end AArch64.Interior
end LinkReference
