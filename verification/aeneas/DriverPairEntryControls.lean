import DriverPairEntry

/-! A provider-first table, equal confirming hashes and two different
valid addresses in one RX segment. A stale or transposed slot can pass
the access check while sending execution to the wrong definition. -/
namespace DriverPairEntry.Controls
open LinkReference.Equivalence DriverWinnerGate DriverCallerProviders
open DriverHeaderReturn DriverImageEnters SystemLink.Meaning

private def hash (_ : String) : UInt64 := 0
private def route (s : String) := if s = "_start" then 15 else 0
private def cs := result 15 0 hash
private def layout : Layout := fun file sect =>
  if sect = 1 then some ⟨0x402004,if file = 0 then 3 else 12⟩ else none
private def old : List UInt64 := [0,0x402010]
private def good : List (Nat × UInt64) := [(1,0x402007),(0,0x402010)]
private def swapped : List (Nat × UInt64) := [(1,0x402010),(0,0x402007)]

/-- These are the rows obtained by readInfoAs on a.o and b.o.
The caller's undefined row is not a possible section source. -/
theorem witness :
    ∃ infos, Decoded buffers infos ∧ Writes cs infos layout old good ∧
      ¬ Writes cs infos layout old swapped ∧
      ¬ Writes cs infos layout old [(0,0x402010)] ∧
      assign infos layout (0,2) = none ∧
      Bound (resolve cs hash (stores old good)) route hash 0x402007 := by
  obtain ⟨infos,rows⟩ := available
  have l := (rows.rows (a := 0) (by rw [DriverCallerProviders.size]; decide)).2.2
  have r := (rows.rows (a := 1) (by rw [DriverCallerProviders.size]; decide)).2.2
  have caller : assign infos layout (0,1) = some 0x402007 := by
    unfold assign
    rw [← Array.getElem?_toList,l]
    rfl
  have callee : assign infos layout (1,1) = some 0x402010 := by
    unfold assign
    rw [← Array.getElem?_toList,r]
    rfl
  have wrote : Writes cs infos layout old good := by
    refine ⟨by decide,?_,?_⟩
    · rintro (_ | _ | i) lt
      · exact ⟨0x402010,by decide⟩
      · exact ⟨0x402007,by decide⟩
      · change i+2 < 2 at lt
        omega
    · intro i v mem
      simp only [good,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact caller
      · exact callee
  refine ⟨infos,rows,wrote,?_,?_,?_,?_⟩
  · intro bad
    have wrong : assign infos layout (0,1) = some 0x402010 := bad.step 1 0x402010 (by decide)
    rw [caller] at wrong
    contradiction
  · intro bad
    obtain ⟨w,hit⟩ := bad.visit 1 (by decide)
    simp at hit
  · unfold assign
    rw [← Array.getElem?_toList,l]
    rfl
  · have left : route "_start" < 16 := by decide
    have right : route "f" < 16 := by decide
    have table : cs = published route hash := (published_eq hash left right).symm
    exact (bound rows left right table (piece := ⟨0x402004,3⟩) rfl wrote rfl).1

private def check (trace : List (Nat × UInt64)) (flags : UInt32) (n : UInt64) := do
  let x : Segment := ⟨flags,4096,0x402000,0x402000,n,32,4096⟩
  let rows : List Segment :=
    [⟨4,0,0x400000,0x400000,288,288,4096⟩,x,⟨6,8192,0x404000,0x404000,2,2,4096⟩]
  let src : DriverTypedHeader.Source Nat Nat Segment Unit :=
    ⟨[0,1,2],[0,1,2],(),0,[],0,0,0,4,0,false,false⟩
  let b ← (DriverImageEnters.finish (resolve cs hash (stores old trace)) "_start"
    (fun _ => .error ()) () ⟨0,0,0,8200,0,5⟩ id (DriverTypedHeader.result src true (some 0) rows)
    (LinkRoutes.zeros 8520)).toOption
  let f ← (File.open b (some (0,0))).toOption
  let addr := f.view.start
  return (addr,f.view.allows 5 addr 9,f.view.offset b addr 9)

#guard check good 5 32 == some (0x402007,true,some 4103)
#guard check swapped 5 32 == some (0x402010,true,some 4112)
#guard check [(0,0x402010)] 5 32 == some (0x402010,true,some 4112)
#guard check good 4 32 == some (0x402007,false,some 4103)
#guard check good 5 15 == some (0x402007,true,none)

#print axioms witness
end DriverPairEntry.Controls
