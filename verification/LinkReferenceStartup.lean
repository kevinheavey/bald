import LinkReferenceLayout
import LinkReferenceStore

/-! On x86-64 the .init and .fini output sections consist of
fall-through code fragments. Their alignment gaps have instructions
of their own. Other output sections retain ordinary zero padding. -/
namespace LinkReference.Startup
open LinkObjects

/-- Align consecutive pieces of the same routine. An explicit
location-counter advance past the natural alignment is script data. -/
def fallThrough (first next : Packing.Piece) :=
  startup first.part.name first.part.flags && first.part.name == next.part.name &&
  !first.part.zeroFill && !next.part.zeroFill && next.addr == Packing.start next.part first.stop

def gap (first next : Slot) : List Cell :=
  if first.index == next.index && fallThrough first.piece next.piece then
    (List.range (next.file - first.fileStop)).map fun i => ⟨first.fileStop+i,1,0x90⟩
  else []

def padding (xs : List Slot) := (xs.zip xs.tail).flatMap fun (a,b) => gap a b

theorem padding_iff {xs : List Slot} {c : Cell} : c ∈ padding xs ↔
    ∃ a b, (a,b) ∈ xs.zip xs.tail ∧ a.index = b.index ∧ fallThrough a.piece b.piece ∧
      a.fileStop ≤ c.pos ∧ c.pos < b.file ∧ c.width = 1 ∧ c.val = 0x90 := by
  simp only [padding,List.mem_flatMap,Prod.exists]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  unfold gap
  split
  · rename_i yes
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    simp only [List.mem_map,List.mem_range]
    constructor
    · rintro ⟨i,h,rfl⟩
      exact ⟨yes.1,yes.2,Nat.le_add_right ..,by dsimp; omega,rfl,rfl⟩
    · obtain ⟨p,n,v⟩ := c
      simp only
      rintro ⟨_,_,lo,hi,rfl,rfl⟩
      exact ⟨p-a.fileStop,by omega,by rw [Nat.add_sub_of_le lo]⟩
  · rename_i no
    simp only [Bool.and_eq_true,beq_iff_eq,not_and] at no
    simp only [List.not_mem_nil,false_iff]
    exact fun h => no h.1 h.2.1

end LinkReference.Startup
