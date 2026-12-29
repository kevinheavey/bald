import DriverWinnerGate

/-! Exercise real rows, both base orders, a shared hash and broken slots.
The controls concern only the caller and provider. -/
namespace LinkReference.Equivalence.DriverWinnerGate.Controls
open DriverPositiveExample
open SystemExample (b)

theorem sharedHash (h : UInt64) :
    let hash := fun _ : String => h
    walkShard [start hash,useF hash,provider hash] = [entry hash,target hash] := by
  intro hash
  exact (shard 4 4 4 hash).1.trans (shard 4 4 4 hash).2

theorem earlierProvider (h : String → UInt64) :
    collect walkShard (pairRows 15 0 h) = [target h,entry h] := by
  obtain ⟨same,order⟩ := indices (a := 15) (b := 0) (by decide) (by decide) h
  exact same.trans order

theorem missingUse (h : String → UInt64) :
    ¬ Exact (walkShard [start h,provider h]) 0 0 := by
  simp [Exact,idAt,walkShard,number,intern,start,provider,List.modify,visit,
    LinkBinding.Mir.select,List.findIdx?,List.findIdx?.go]

theorem swapped (h : String → UInt64) :
    readRows h (fun _ _ => true) 0 [b.symbols,PC.a.symbols]
      [[some 1,some 2],[some 1]] = none := by rfl

theorem lost (h : String → UInt64) :
    readRows h (fun i _ => i == 0) 0 [PC.a.symbols,b.symbols]
      [[some 1,some 2],[some 1]] = none := by rfl

theorem hole (h : String → UInt64) :
    readRows h (fun _ _ => true) 0 [PC.a.symbols,b.symbols]
      [[some 1,none],[some 1]] = none := by rfl

theorem wrongId (h : String → UInt64) :
    let initial := [entry h,{target h with winner := none, slots := [(0,2)]}]
    ¬ Exact (initial.modify 0 (fun c => visit c (provider h))) 0 0 := by
  intro initial bad
  have eq : (none : Option Position) = some (1,1) := bad.2.2.2.2.2.2
  contradiction

#print axioms sharedHash
#print axioms earlierProvider
#print axioms missingUse
#print axioms swapped
#print axioms lost
#print axioms hole
#print axioms wrongId
end LinkReference.Equivalence.DriverWinnerGate.Controls
