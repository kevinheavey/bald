import DriverPcPreserve
import DriverWritersExamples

/-! The example layout gives the input arm one loaded room and eight
unloaded bytes immediately before the tables. Use both, in reverse order. -/
namespace DriverPcPreserve.Controls
open LinkRoutes DriverWriters DriverWriters.Examples DriverJobJoin

private def start (j : Bool) := if j then 96 else 64
private def len (j : Bool) := if j then 8 else 1
private def src : List UInt8 := List.replicate 8 0
private def changes : Stores := [(99,1),(100,0),(101,0),(102,0)]
private def payload (j : Bool) : Stores :=
  if j then emit 96 src ++ changes else [(64,0)]
private def one : Content := ⟨[true,false].flatMap payload,content.notes⟩
private def frames : Stores := [(80,2)]
private def tables : Stores := [(104,3)]
private def headers : Stores := [(0,0x7f)]
private def queue := [one.inputs ++ one.notes,[],frames,tables,headers]

private theorem facts : (plan 80).Facts (groups one [] frames tables headers) where
  checked := checked
  fits := by intro g; cases g <;> decide
  contents := by
    apply preserves_of_mem
    have bounds : ∀ x ∈ one.inputs, x.1 = 64 ∨ 96 ≤ x.1 ∧ x.1 < 104 := by decide
    intro x m
    rcases bounds x m with h | h
    · rw [h]
      exact exampleFacts.contents.store (x := (64,0)) List.mem_cons_self (by decide)
    · exact .inr h
  dynamic := fun _ _ _ => rfl
  unwind := exampleFacts.unwind
  leaves := exampleFacts.leaves
  notes := exampleFacts.notes
  symbols := exampleFacts.symbols
  elf := exampleFacts.elf

/-- The header interrupts the copy and a frame interrupts the edits.
The last input store is below the copied interval. -/
private def ticks : List (Option Nat) :=
  [0,4,0,0,0,0,0,0,0,0,2,0,0,0,0,3,0,1,2,3,4,0].map some

set_option maxRecDepth 4096 in
theorem accepted :
    ∃ es b before later, DriverAppliedJobs.applyJobs queue (zeros 112) ticks = some (es,b) ∧
      one.inputs = before ++ (emit 96 src ++ changes) ++ later ∧
      (∀ z ∈ later, z.1 < 96 ∨ 104 ≤ z.1) ∧ b.data[99]? = some 1 := by
  have run : ∃ es b, DriverAppliedJobs.applyJobs queue (zeros 112) ticks = some (es,b) ∧
      history 0 es = ([true,false].flatMap payload ++ one.notes).map some ++ [none] ∧
      b.data[99]? = some 1 := by exact ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨es,b,exec,fifo,read⟩ := run
  obtain ⟨l,r,trace,_,away,_⟩ := scheduled start len payload facts
    (checked := [false,true]) (target := true) (issued := [true,false])
    (by decide) (List.Perm.swap _ _ _) (by decide) (by decide)
    (src := src) (edits := changes) (by decide) rfl rfl exec fifo
  exact ⟨es,b,l,r,exec,trace,away,read⟩

/-- Neither an overlapping neighbour nor a store outside a valid job
can pass the geometry checks. A replayed job fails permutation. -/
theorem rejected :
    ¬ [95,102].Pairwise (fun a b : Nat => a + 8 ≤ b) ∧
    ¬ (∀ x ∈ (payload false ++ [(99,1)]), start false ≤ x.1 ∧ x.1 < start false + len false) ∧
    ¬ [false,true].Perm [true,false,true] := by
  refine ⟨by decide,by decide,fun h => ?_⟩
  exact absurd h.length_eq (by decide)

#print axioms accepted
#print axioms rejected
end DriverPcPreserve.Controls
