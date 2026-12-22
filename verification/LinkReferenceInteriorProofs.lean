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

namespace AArch64.Interior

theorem nearby (cut n : Nat) (aligned : cut%4 = 0) (room : 32 ≤ n)
    (multiple : n%8 = 0) (jump : Bool) :
    let pc := cut+n
    let stop := pc/8*8
    let a := island (leadingStart stop jump) true jump
    cut+4 ≤ a.first ∧ a.stop ≤ pc ∧ a.offset % 4 = 0 ∧ pc - a.offset ≤ 20 := by
  cases jump <;> simp [island,leadingStart,Island.stop] <;> omega

theorem sequential {n inst : Nat} (cut : Nat) (ok : branch 5 n = .ok inst) :
    inst / 67108864 = 5 ∧ (cut : Int) + branchDelta inst = ↑(cut+n) := by
  obtain ⟨opcode,delta⟩ := branch_read ok
  exact ⟨opcode,by omega⟩

open Arch LinkObjects LinkPlan LinkResolve Relr.Elf

/-- Exercise the actual planner and instruction encoder without
materializing the unused bytes of a multi-gigabyte contribution.
Both the leading and trailing areas are beyond unconditional B range. -/
private def extreme (side : Nat) : ResultOf Unit := do
  let opt : LinkOptions := {}
  let entry : Defn := ⟨key opt.start.bytes,1,side,1,12,2,none⟩
  let dest : Defn := ⟨key (LinkReserved.ascii "finish"),2,0,1,8,2,none⟩
  let obj := {opt.command with defs := [entry,dest], fileSlot := some 0}
  let part := fun id n => Part.mk ⟨obj,id,[],false,false,[],none⟩ n 6 false
    (LinkReserved.ascii ".text") 8 [] 0 [] false none
  let j ← selectParts false opt .reference ⟨[obj],[],.lazy⟩
    [part 1 (side*2+16),part 2 8] []
  let r : Fixup := {
    owner := 1, offset := side+4, code := 279, original := 0x37080000,
    operand := some ⟨dest.key,false⟩, addend := 0, width := 4, relax := true}
  let p : InputPlan := ⟨{backend with extend := control}, j, [r], []⟩
  need (!inRange (r.destination j - r.place j) && !(Dispatch.prepare p).isOk)
    "expected distant dispatcher"
  let plan ← prepare p
  let out ← plan.finish
  let some e := plan.rows.head? | throw "missing branch"
  let some stop := e.leadingEnd | throw "missing reservation"
  let some a := out.parts.find? (·.block.id == 1) | throw "missing caller"
  let some b := a.block.sites.find? (·.offset == e.offset) | throw "missing TBNZ"
  need (e.offset == r.offset+32 && scaledDelta b.addend.toNat 14 == -20) "incorrect local hop"
  let atWord := fun off w => a.block.sites.any fun s =>
    s.offset == off && s.kind == .abs32 && s.addend == w
  need (atWord r.offset 0x14000008 && atWord (stop-16) 0x58000050 &&
    atWord (stop-12) 0xd61f0200) "incorrect guard or literal transfer"
  need (a.block.sites.any fun s => s.offset == stop-8 && s.kind == .abs64 &&
    s.key == some dest.key && s.addend == 0) "incorrect pointer"

#guard [2^27,2^28,2^32,2^38].all fun n => (extreme n).isOk

end AArch64.Interior
end LinkReference
