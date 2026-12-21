import LinkReferenceOrigin
import LinkReferenceScriptRoots

/-! Follow the chosen entry and each strong external through the
ordinary object reader, winner lookup and GC. More roots may have been
appended for script expression dependencies. -/
namespace LinkReference.ScriptRoots
open LinkObjects LinkResolve

variable {opt base : LinkOptions} {explicit : Bool} {r : Roots}
  {reg arc : List ByteArray} {gc : Bool} {j : Job}

/-- Script and command-line precedence determines the input definition
used as the executable entry, independently of later assignments. -/
theorem winner (ok : parseWith reg arc gc opt .reference = .ok j)
    (chosen : opt.start = (applyRoots base explicit r).start) :
    lookup j.source.input (key (entry base explicit r).bytes) = some j.start := by
  have h := (parsed_plan ok).entry
  rw [chosen] at h
  exact h

/-- A chosen provider for EXTERN survives collection without any
incoming relocation. It must be the selected, unmasked occurrence. -/
theorem kept {ps : List Part} {p : Part} {d : Defn} {n : SymbolName} {extra}
    (ok : parseWith reg arc gc opt .reference = .ok j)
    (decoded : decodeWith reg arc opt .reference = .ok (j.source.input,ps,j.absolute))
    (forced : opt.forced = (applyRoots base explicit r).forced ++ extra)
    (named : n ∈ r.externals) (win : lookup j.source.input (key n.bytes) = some d)
    (member : p ∈ ps) (chosen : LinkPlan.belongs j.source p.block)
    (id : d.sectionId = p.block.id) :
    p.block.id ∈ j.source.roots ∧ p ∈ j.parts := by
  obtain ⟨roots,live⟩ := (parsed_plan ok).roots decoded
  have root : p.block.id ∈ j.source.roots := by
    rw [roots,← id]
    apply List.mem_append_left
    rw [LinkOptions.roots,forced]
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨n,?_,?_⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ named)
    · simp [win]
  refine ⟨root,?_⟩
  rw [live]
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨member,chosen⟩,?_⟩
  simp only [Function.comp_apply,LinkPlan.reachable,Bool.or_eq_true,List.contains_iff_mem,live_exact]
  exact .inr (.root root)

end LinkReference.ScriptRoots
