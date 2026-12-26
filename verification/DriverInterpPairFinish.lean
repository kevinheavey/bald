import DriverInterpPair

/-! A replacement section directory cannot change these program headers.
Check the finishing reader's cut and absence of a build ID on each file. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open DriverNoInterpreter Relr.Elf

private theorem byte_eq (b : ByteArray) (i : Nat) :
    bytes b i = (b.data[i]?.getD 0).toNat := by
  unfold bytes
  split
  · rename_i h
    rw [getElem?_pos b.data i h]
    rfl
  · rename_i h
    rw [getElem?_neg b.data i h]
    rfl

private def protectedTable (b : ByteArray) : Bool :=
  (Format.of b).word == 8 && number b 32 8 == 64 &&
    match LinkFinish.Image.read b with
    | .error _ => false
    | .ok x => x.identity.isNone && 64 + 56 * number b 56 2 ≤ x.cut

private theorem preserve {b out : ByteArray} (safe : protectedTable b = true)
    (absent : NoInterp b) (ext : LinkFinish.Extends b out) : NoInterp out := by
  rcases ext with rfl | ⟨x,read,same⟩
  · exact absent
  simp only [protectedTable,read,Bool.and_eq_true,beq_iff_eq,
    Option.isNone_iff_eq_none,decide_eq_true_eq] at safe
  obtain ⟨⟨word,start⟩,noId,cut⟩ := safe
  have field (p n : Nat) (stop : p+n ≤ x.cut)
      (clear : p+n ≤ 40 ∨ (48 ≤ p ∧ p+n ≤ 60) ∨ 64 ≤ p) :
      number out p n = number b p n := by
    unfold number Relr.Store.read
    congr 1
    apply List.map_congr_left
    intro i mem
    have lt := List.mem_range.mp mem
    rw [byte_eq,byte_eq,same _ (by omega) _ (by simp [noId])]
    simp only [LinkFinish.directoryField,Format.tableField,Format.header,word]
    omega
  intro i hi
  rw [field 56 2 (by omega) (by omega)] at hi
  rw [field 32 8 (by omega) (by omega),start,field _ 4 (by omega) (by omega)]
  simpa only [start] using absent i hi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

both_examples
open LinkObjects LinkEvaluate
evaluated reloaded : ResultOf LinkFinish.Image := LinkFinish.Image.read file

theorem noInterpAfterFinish {out : ByteArray} (ext : LinkFinish.Extends own out) :
    NoInterp out := by
  refine preserve ?_ staticOutput.absent ext
  rw [← file_is]
  unfold protectedTable
  rw [reloaded_is]
  unfold reloaded
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · decide_cbv
  · decide_cbv
  · rfl
  · decide_cbv

#print axioms noInterpAfterFinish
end_examples
end LinkReference.Equivalence.DriverPositiveExample
