import DriverImageEnters

/-! Exercise the actual two copies and File.open. Put the provider first
in global-ID order and leave seven bytes of padding before the caller. -/
namespace DriverImageEnters.Tests
open DriverHeaderReturn DriverTypedHeader SystemLink.Meaning

private def addr : UInt64 := 0x100002007

private def binding (v : UInt64) : Resolution :=
  ⟨fun s => if s = "_start" then some 1 else none,
   fun i => [(1,1),(0,1)][i]?,fun i => [addr+8,v][i]?⟩

private def route (s : String) := if s = "_start" then 15 else 0

/-- Even equal confirming hashes cannot confuse the two global IDs. -/
theorem bound : Bound (binding addr) route (fun _ => 0) addr := by
  have left : route "_start" < 16 := by decide
  have right : route "f" < 16 := by decide
  refine ⟨left,right,?_,?_,?_⟩
  · rw [(winner (fun _ => 0) left right).1]
    decide
  · rw [published_eq _ left right]
    rintro (_ | _ | i) <;> rfl
  · rintro (_ | _ | i) h
    · contradiction
    · rfl
    · contradiction

private def src : Source Nat Nat Segment Unit :=
  ⟨[0,1,2],[0,1,2],(),0,[],0,0,0,4,0,false,false⟩

private def image (v : UInt64) (flags : UInt32) (size : UInt64) :=
  let rows : List Segment :=
    [⟨4,0,0x100000000,0x100000000,288,288,1⟩,
     ⟨flags,4096,0x100002000,0x100002000,size,16,1⟩,
     ⟨6,8192,0x100004000,0x100004000,2,2,1⟩]
  finish (binding v) "_start" (fun _ => .error ()) () ⟨0,0,0,8200,0,5⟩ id
    (result src true (some 0) rows) (LinkRoutes.zeros 8520)

private def check (v : UInt64) (flags : UInt32) (size : UInt64) := do
  let b ← (image v flags size).toOption
  let f ← (File.open b (some (0,0))).toOption
  let a := f.view.start
  return (a == addr.toNat,f.view.allows 5 a 9,f.view.offset b a 9)

#guard check addr 5 16 == some (true,true,some 4103)
#guard check (addr-1) 5 16 == some (false,true,some 4102)
#guard check addr 4 16 == some (true,false,some 4103)
#guard check addr 5 15 == some (true,true,none)
#guard ((binding addr).entry "missing").isNone
#guard ({binding addr with origin := fun _ => none} : Resolution).entry "_start" == none

#print axioms bound
end DriverImageEnters.Tests
