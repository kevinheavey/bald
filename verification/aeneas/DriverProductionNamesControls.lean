import DriverProductionNamesBind

/-! Controls for the finite check and table observations. The negative
test uses invented rows, with no assertion about any hash function. -/
open BaldStage (Parsed)
open bald_resolve_names (Spot)
namespace DriverProductionNames

theorem controls :
    unique [((7,1),[65]),((7,1),[65])] = true ∧
    unique [((7,1),[65]),((7,2),[65,66])] = true ∧
    unique [((7,1),[65]),((7,1),[66])] = false := by decide

variable {τ : Type} [bald_output_apply_types.Foreign τ]
  {us : List (Parsed τ)} {keys : Keys} {r : ReadAt}
  {infos : Nat → Relr.Elf.Objects.FileInfo} {index : Spot → Nat}

theorem repeated (keys : Keys) (r : ReadAt) :
    check keys ([] : List (Parsed τ)) [r,r] = true := by
  simp [check,unique,List.eraseDups_cons]

open Aeneas Aeneas.Std in
/-- Different offsets can spell the same name. The second copy runs
to the end of the table, and the offset at the end yields no bytes. -/
theorem offsets (keys : Keys) :
    let t := Slice.from [65#u8,0#u8,65#u8] (by scalar_tac)
    inspect keys (t,0#u32) = inspect keys (t,2#u32) ∧
      (inspect keys (t,0#u32)).2 = [65] ∧ (inspect keys (t,3#u32)).2 = [] := by
  dsimp only
  rw [inspected,inspected,inspected]
  exact ⟨rfl,rfl,rfl⟩

/-- Two occurrences survive and their numbers coincide. -/
theorem twice {p q table got}
    (answer : Answer us infos index [p,q] table got keys r)
    (a : nameAt us infos index p = some (spelling r))
    (b : nameAt us infos index q = some (spelling r)) :
    [p,q].filter (fun s => decide (identityAt us index s = some (query keys r))) = [p,q] ∧
      ∃ k, table (query keys r) = some k ∧ got p = some k ∧ got q = some k := by
  obtain ⟨i,one,left⟩ := answer.assigned p (by simp) a
  obtain ⟨j,two,right⟩ := answer.assigned q (by simp) b
  cases Option.some.inj (one.symm.trans two)
  exact ⟨by rw [answer.positions]; simp [a,b],i,one,left,right⟩

/-- A missing row and a different spelling cannot yield a hit. -/
theorem absent {p q table got n}
    (answer : Answer us infos index [p,q] table got keys r)
    (a : nameAt us infos index p = none) (b : nameAt us infos index q = some n)
    (other : n ≠ spelling r) : table (query keys r) = none := by
  apply answer.miss.mpr
  intro s hs
  rcases List.mem_cons.mp hs with rfl | h
  · simp [a]
  · rw [List.mem_singleton.mp h,b]
    exact fun e => other (Option.some.inj e)

#print axioms controls
#print axioms repeated
#print axioms offsets
#print axioms twice
#print axioms absent
end DriverProductionNames
