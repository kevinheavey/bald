import LinkReferenceArchFrameExtent

/-! Padding changes preserve the full decoded program, the target
interval and every location update. Matching trailing bytes alone
cannot show that a zero is a DW_CFA_nop rather than an operand. -/
namespace LinkReference.Arch.Frame.Extent

private theorem selected {test : Prop} [Decidable test] {value out : Record}
    (ok : (if test then some value else none) = some out) : test ∧ value = out := by
  split at ok
  · exact ⟨by assumption,Option.some.inj ok⟩
  · contradiction

theorem preserved {r size out} (ok : resize r size = some out) :
    out.size = size ∧ out.pc = r.pc ∧ out.code = r.code ∧ out.first = r.first ∧ out.stop = r.stop ∧
    out.payload.take 4 = r.payload.take 4 ∧ out.updates = r.updates ∧
    (∀ u ∈ r.updates, u.offset+u.width ≤ out.size) ∧
    Frames.Stream.Preserved (r.payload.drop 4) (out.payload.drop 4) := by
  unfold resize at ok
  dsimp only at ok
  obtain ⟨⟨_,length,range,bound,decode⟩,eq⟩ := selected ok
  cases eq
  refine ⟨length,rfl,rfl,rfl,rfl,range,rfl,?_,decode⟩
  rw [length]
  exact bound

theorem decode {r size out} (ok : resize r size = some out)
    (different : r.payload.drop 4 ≠ out.payload.drop 4) :
    ∃ ops, Frames.Cfa.program (r.payload.drop 4) = some ops ∧
      Frames.Cfa.program (out.payload.drop 4) = some ops := by
  obtain ⟨_,_,_,_,_,_,_,_,same⟩ := preserved ok
  rcases same with eq | ⟨_,found,eq⟩
  · exact False.elim (different eq.symm)
  obtain ⟨ops,h⟩ := Option.isSome_iff_exists.mp found
  exact ⟨ops,h,eq.trans h⟩

end LinkReference.Arch.Frame.Extent
