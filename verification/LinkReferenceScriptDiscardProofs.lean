import LinkReferenceOrigin

/-! Connect ordered input exclusions to the complete decoded list,
including COMDAT losers and unselected archive members. -/
namespace LinkObjects
open LinkResolve LinkPlan Relr.Dynamic

theorem first_rule {cs x c} :
    Script.first cs x = some c ↔ Script.claims c x ∧
      ∃ before after, cs = before ++ c :: after ∧ ∀ b ∈ before, !Script.claims b x :=
  List.find?_eq_some_iff_append

private theorem slot (p : Part) :
    p.scriptInput.index + LinkIndex.stride * p.scriptInput.file = p.block.id := by
  exact Nat.mod_add_div p.block.id LinkIndex.stride

theorem exclusions {reg arc gc opt j ps}
    (parsed : parseWith reg arc gc opt .reference = .ok j)
    (decoded : decodeWith reg arc opt .reference = .ok (j.source.input,ps,j.absolute)) :
    j.source.excluded = opt.excluded j.source.input ps ∧
    (opt.orphanPolicy = some .error → opt.orphans j.source.input j.parts = []) := by
  obtain ⟨⟨i,parts,abs⟩,read,rest⟩ := bind_read parsed
  rw [read] at decoded
  dsimp only [selectParts,LinkResolve.winners] at rest
  split at rest <;> try contradiction
  obtain ⟨_,_,next⟩ := bind_read rest
  obtain ⟨_,_,test⟩ := bind_read next
  obtain ⟨_,valid,h⟩ := bind_read test
  cases h
  cases decoded
  refine ⟨rfl,?_⟩
  intro strict
  simpa only [strict,beq_self_eq_true,ite_true,List.isEmpty_iff] using checked valid

theorem removed {opt : LinkOptions} {i ps cs id}
    (parsed : opt.script.bind Script.script = some cs) :
    id ∈ opt.excluded i ps ↔ ∃ p ∈ ps, p.block.id = id ∧
      (Script.spelling p.scriptInput).startsWith Script.privateTag = false ∧
      ((∃ c, Script.first (opt.fileRules i cs) p.scriptInput = some c ∧ Script.dropping c) ∨
        (Script.first (opt.fileRules i cs) p.scriptInput = none ∧ opt.orphanPolicy = some .discard)) := by
  rw [LinkOptions.excluded,parsed]
  simp only [List.mem_map,List.mem_filter,Script.excluded_iff,Bool.not_eq_true']
  constructor
  · rintro ⟨x,⟨⟨⟨p,hp,rfl⟩,why⟩,name⟩,eq⟩
    exact ⟨p,hp,(slot p).symm.trans eq,name,why⟩
  · rintro ⟨p,hp,rfl,name,why⟩
    exact ⟨p.scriptInput,⟨⟨⟨p,hp,rfl⟩,why⟩,name⟩,slot p⟩

theorem live_allowed {reg arc gc opt j p}
    (parsed : parseWith reg arc gc opt .reference = .ok j) (mem : p ∈ j.parts) :
    p.block.id ∉ j.source.excluded := by
  have m := List.mem_map_of_mem (f := Part.block) mem
  rw [(parse_origin parsed).1] at m
  have active := (List.mem_filter.mp (List.mem_filter.mp m).1).2
  exact (of_decide_eq_true active).2.2

theorem orphan_error {reg arc gc opt j p cs}
    (parsed : parseWith reg arc gc opt .reference = .ok j)
    (strict : opt.orphanPolicy = some .error)
    (source : opt.script.bind Script.script = some cs) (mem : p ∈ j.parts)
    (real : (Script.spelling p.scriptInput).startsWith Script.privateTag = false) :
    ∃ c, Script.first (opt.fileRules j.source.input cs) p.scriptInput = some c := by
  obtain ⟨_,decoded⟩ := (parsed_plan parsed).inputs
  have ok := (exclusions parsed decoded).2 strict
  rw [LinkOptions.orphans,source] at ok
  cases h : Script.first (opt.fileRules j.source.input cs) p.scriptInput with
  | some c => exact ⟨c,rfl⟩
  | none =>
    have used := (Script.orphan_iff ..).mp h
    have miss := (Script.omitted _ (j.parts.map Part.scriptInput) _).mpr
      ⟨List.mem_map_of_mem mem,used⟩
    apply False.elim
    exact List.not_mem_nil (a := p.scriptInput) (ok ▸ List.mem_filter.mpr ⟨miss,by simp [real]⟩)

end LinkObjects
