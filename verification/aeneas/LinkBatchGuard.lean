import LinkBatchRetained
import LinkGuardHistory

/-! Recover translated section writers after an untrusted proposal,
even at a position following any number of sparse retries or refusals. -/
open LinkObjects LinkReference
namespace LinkGuard

theorem sections {s : State} {xs ys : List Edit} {e : Edit} {u : Image}
    (ok : (run s (xs ++ e :: ys)).1[xs.length]? = some (.ok u))
    (host : Batch.InCore e.input.request) :
    let prev := (run s xs).2
    ∃ j b, repair prev e = .ok u ∧ fresh e = .ok b ∧ Installed prev e j u b ∧
      ((Batch.catalog j).length ≤ 2^64 →
        LinkRetained.Sections e.input.request j u.cache.placement u.file ∧
        LinkRetained.Sections e.input.request j (layout j) b) := by
  obtain ⟨nth,_,_⟩ := at_edit s xs e ys
  have made := Option.some.inj (nth.symm.trans ok)
  obtain ⟨j,b,linked,good⟩ := installed made
  exact ⟨j,b,made,linked,good,fun small =>
    ⟨LinkRetained.sections good.parsed good.valid host small,
     LinkRetained.sections good.parsed good.fresh host small⟩⟩

run_cmd do
  for ax in ← Lean.collectAxioms ``sections do
    unless [``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected dependency {ax} in LinkGuard.sections"

end LinkGuard
