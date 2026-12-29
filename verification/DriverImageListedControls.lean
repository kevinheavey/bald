import DriverImageListed

/-! Mutations of the returned reads and storage, with arbitrary assigned addresses. -/
namespace LinkReference.Equivalence.DriverImageListed
open SystemLink.Meaning DriverPositiveExample

variable {α β : Type} {read : Nat → Nat → Option (α × Nat)}
  {t d z : α} {number : α → Option Nat} {extra : List Section}

/-- Using the shorter traversal as storage loses both BSS keys. -/
theorem truncated (allowed : PC.program.allows extra = true)
    (six : Six read t d z) (ht : number t = some 0) (hd : number d = some 1)
    (hz : number z = some 2) (a b : β) (addr : β → Nat) :
    (rows (PC.program.grown extra) read number [a,b] addr).map Prod.fst = [0,1,3,4] := by
  obtain ⟨r,s,u,v,w,y⟩ := six
  rw [rows,retained allowed,DriverNoGrowPair.positions]
  simp [r,s,u,v,w,y,ht,hd,hz]

/-- Removing just the second file's zero-sized contribution must not
be hidden by the other contribution at the same address. -/
theorem missing (allowed : PC.program.allows extra = true)
    (six : Six read t d z) (ht : number t = some 0) (hd : number d = some 1)
    (hz : number z = some 2) (a b c : β) (addr : β → Nat) :
    let damaged := fun f n => if (f,n) = (1,3) then none else read f n
    (rows (PC.program.grown extra) damaged number [a,b,c] addr).map Prod.fst = [0,1,2,3,4] := by
  obtain ⟨r,s,u,v,w,_⟩ := six
  intro damaged
  rw [rows,retained allowed,DriverNoGrowPair.positions]
  simp [damaged,r,s,u,v,w,ht,hd,hz]

theorem shifted (six : Six read t d z) :
    ¬ Six (fun f n => if (f,n) = (1,1) then some (t,7) else read f n) t d z ∧
    read 1 1 ≠ read 0 1 := by
  obtain ⟨r,_,_,v,_⟩ := six
  simp [Six,r,v]

#print axioms truncated
#print axioms missing
#print axioms shifted
end LinkReference.Equivalence.DriverImageListed
