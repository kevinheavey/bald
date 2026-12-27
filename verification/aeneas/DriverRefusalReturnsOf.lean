import DriverDiagLiveUse

/-! The GNU collector's relocation lookup returns on either value of the
candidate mask. In particular it needs no global provider invariant. -/
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverDiagLive bald_undefined_collect
open bald_input_types (GlobalId)

namespace LinkReference.Equivalence.DriverRefusalReturns
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem lookupBit {inputs : Inputs (σ := σ)} (gnu : inputs.ld_lld = false)
    {file : Std.Usize} {obj r g} (names : Names inputs.file_globals file.val obj r g)
    {bit : Bool} (is : inputs.candidate.val[(show Std.U32 from g).val]? = some bit) :
    candidate_of inputs file obj r = ok (if bit then some g else none) := by
  obtain ⟨sym,is_symbol,not_local,gs,is_globals,is_global⟩ := names
  have wide : (UScalar.cast .Usize sym).val = sym.val := by simp
  obtain ⟨n,sub,wrap,vn⟩ := Straight.minusSize (UScalar.cast .Usize sym) obj.first_global
    (by rw [wide]; exact not_local)
  have row : global_of inputs.file_globals file n = ok (some g) := by
    have a : Slice.index_usize inputs.file_globals file = ok gs := indexed is_globals
    have b : gs.val[n.val]? = some g := by rw [vn,wide]; exact is_global
    simp [global_of,a,core.slice.Slice.get,core.slice.index.Usize.get,b,core.option.Option.copied]
  have c : Slice.index_usize inputs.candidate (UScalar.cast .Usize (show Std.U32 from g)) = ok bit :=
    indexed (by simpa using is)
  unfold candidate_of
  simp only [is_symbol,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok]
  rw [ite_eq_right (by rw [UScalar.lt_equiv,wide]; omega)]
  have lifted : ∀ x : Std.Usize, lift x = ok x := fun _ => rfl
  simp only [core.option.Try.branch,bald_input_types.GlobalId.index,bind_ok, *]
  cases bit <;> rfl

theorem candidateOf {res : bald_resolve_types.Resolution (σ := σ)} {inputs id rows}
    {ref : Reference res inputs id} (site : PC32 ref rows) (gnu : inputs.ld_lld = false)
    (marks : Slice Bool) (needDead : Bool) (size : marks.val.length = res.globals.val.length)
    {file : Std.Usize} (atFile : file.val = ref.source.file) :
    ∃ bit, marks.val[(show Std.U32 from id).val]? = some bit ∧
      candidate_of (seen res.globals.deref res.file_globals.deref inputs marks needDead)
        file ref.source.obj site.relocation = ok (if bit then some id else none) := by
  have inside : (show Std.U32 from id).val < marks.val.length := size.symm ▸ ref.inRange
  have atBit := List.getElem?_eq_getElem inside
  refine ⟨_,atBit,lookupBit gnu ?_ atBit⟩
  refine ⟨ref.source.index,symbolIndex site,ref.source.external,ref.source.row,?_,ref.source.maps⟩
  rw [atFile]
  simpa [seen,alloc.vec.Vec.deref] using ref.source.atRow

#print axioms candidateOf
end LinkReference.Equivalence.DriverRefusalReturns
