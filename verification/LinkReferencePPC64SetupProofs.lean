import LinkReferencePPC64Setup

/-! Read the immediate halves of an absolute TOC prologue. Each
accepted observation identifies the exact register pair and the
two input relocations, even before the common field audit. -/
namespace LinkReference.Arch.Infer.PowerSetup
open LinkObjects LinkPlan Relr.Elf PPC64

theorem observed {v p hi pair} (ok : observe v p hi = some pair) :
    pair.hi = hi ∧ hi.code = 252 ∧ hi.key = some tocKey ∧ hi.addend = 0 ∧
    pair.lo ∈ p.rows ∧ pair.lo.owner = hi.owner ∧ pair.lo.offset = hi.offset+4 ∧
    pair.lo.code = 250 ∧ pair.lo.key = hi.key ∧ pair.lo.addend = 4 ∧
    ∃ pc a b, v.pc hi = some pc ∧ v.read pc 4 = some a ∧ v.read (pc+4) 4 = some b ∧
      a/65536 = 0x3c40 ∧ b/65536 = 0x3842 ∧
      halves (a%65536) (b%65536) false = pair.value ∧ bias ≤ pair.value := by
  simp only [observe,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,tag,lo,found,_,_,_,_,pc,atPC,a,first,b,second,_,ops,_,limit,rfl⟩ := ok
  have low := List.find?_some found
  simp [guard] at tag ops limit
  simp only [Bool.and_eq_true,beq_iff_eq] at low
  refine ⟨rfl,tag.1,tag.2.2,tag.2.1,List.mem_of_find?_eq_some found,
    low.1.1.1.1,low.1.1.1.2,low.1.1.2,low.2,low.1.2,pc,a,b,atPC,first,second,ops.1,ops.2,?_⟩
  dsimp only
  omega

theorem unchanged (v : View) (p : InputPlan)
    (noneSeen : ∀ r ∈ p.rows, observe v p r = none) : shape v p = p := by
  have empty : p.rows.filterMap (observe v p) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x mem
    obtain ⟨r,row,someHit⟩ := List.mem_filterMap.mp mem
    rw [noneSeen r row] at someHit
    cases someHit
  simp [shape,empty]

end LinkReference.Arch.Infer.PowerSetup
