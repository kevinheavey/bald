import DriverCommonBridgeTags
import DriverBinderResultObjects
import DriverStripPairCommand

/-! The caller of the resolver can supply Together for any shard of
the pair (in particular DirectRows.together). No assumption about
which globals win or which symbol numbers the table supplies. -/
namespace LinkReference.Equivalence.DriverCommonBridge
open DriverPositiveExample DriverGnuDomain DriverStripParity.Controls
open Aeneas Aeneas.Std Result Relr.Elf.Objects
open bald_resolve_walk bald_resolve_walk.DriverBinderResult

theorem intake (strip : Bool) :
    Domain PC.files (argv strip paths) ∧
    AsksSystemFor inv PC.files (argv strip paths) PC.program ∧
    [PC.files.read "a.o",PC.files.read "b.o"] = pair.map some := by
  refine ⟨?_,?_,rfl⟩
  · cases strip
    · exact unstripped
    · exact stripped
  · cases strip
    · exact DriverStripPair.asked .plain
    · exact DriverStripPair.asked .stripped

/-- Pull both the local and global bounds back through the actual
readInfoAs call, independently of file and symbol numbering. -/
theorem short {b : ByteArray} (file : b ∈ pair) {f : FileInfo}
    (read : readInfoAs 8 1 b = .ok f) {i : Nat} {z} (atZ : f.symbols[i]? = some z) :
    z.sect ≤ 1 := by
  have hit := List.mem_map_of_mem (f := decoded) file
  rw [numeric.1,decoded,read] at hit
  have row : (z.binding,z.sect) ∈ tags f := List.mem_map_of_mem (by
    simpa using Array.mem_of_getElem? atZ)
  simp only [Except.toOption,Option.map_some,List.mem_cons,List.not_mem_nil,or_false,
    Option.some.injEq] at hit
  rcases hit with h|h <;> rw [h] at row <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row <;> omega

variable {ρ α T : Type} [bald_resolve_walk.Foreign ρ] [bald_output_apply_types.Foreign α]
  {inputs : Inputs (σ := ρ)} {on : bald_resolve_walk.Contents} {us : List (BaldStage.Parsed α)}
  {m : BaldStage.Match} {infos : Nat → FileInfo}

theorem every (same : Together inputs on us m pair [] infos infos) : NoCommon inputs := by
  have bound : ∀ f < inputs.files.val.length, ∀ (k : Nat) z,
      (infos f).symbols[k]? = some z → z.sect ≤ 1 := by
    intro f lt k z atZ
    have idx : f < m.slots.length := by rw [same.length]; exact lt
    obtain ⟨_,_,_,_,file,read,_⟩ := same.file f _ _ (List.getElem?_eq_getElem idx)
      (List.getElem?_eq_getElem lt)
    exact short (List.mem_of_getElem? file) read atZ
  apply allRows same
  · intro f lt k z atZ _
    have := bound f lt k z atZ
    omega
  · intro f lt k z atZ _
    have := bound f lt k z atZ
    unfold LinkIndex.inputCommon LinkIndex.inputLargeCommon
    omega

theorem numbered (same : Together inputs on us m pair [] infos infos)
    (inst : Table (σ := ρ) T) : Numbered inst inputs :=
  fun _ f read _ _ _ _ _ x got => every same f (index_mem read) x (index_mem got)

/-- In command order both files must actually be present. Count
the rows in the resolver slices, including the two null symbols. -/
theorem population (same : Together inputs on us m pair [] infos infos)
    (order : m.slots = [0,1]) :
    inputs.files.val.map (fun f => f.symbols.val.length) = [3,2] := by
  have size : inputs.files.val.length = 2 := same.length.symm.trans (by rw [order]; rfl)
  apply List.ext_getElem (by rw [List.length_map,size]; rfl)
  intro i left right
  rw [List.getElem_map]
  have lt : i < 2 := right
  have inside : i < inputs.files.val.length := by omega
  have idx : m.slots[i]? = some i := by
    rw [order]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  obtain ⟨_,_,_,_,file,read,_,one⟩ := same.file i _ _ idx (List.getElem?_eq_getElem inside)
  have h := congrArg (fun t => t[i]?) numeric.1
  rw [List.getElem?_map,file,Option.map_some,decoded,read] at h
  have len := one.reads.symbols.1
  rw [one.carried.symbols,List.length_map] at len
  rw [len]
  change (infos i).symbols.size = _
  have measure : (tags (infos i)).length = (infos i).symbols.size := by simp [tags]
  rw [← measure]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    simp only [Except.toOption,Option.map_some,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.some.injEq] at h <;> rw [h] <;> rfl

#print axioms population
#print axioms intake
#print axioms short
#print axioms every
#print axioms numbered
end LinkReference.Equivalence.DriverCommonBridge
