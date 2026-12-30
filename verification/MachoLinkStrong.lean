import MachoLinkExported

/-! What a name stands for if a file has a strong definition of it: that one. -/
namespace MachoLink.Bald
open CoreLink
open MachoLink.Meaning (Link)

/-- **A strong definition is the chosen one.** -/
theorem strong_home {l : Link} (chosen : l.Chosen) {f k : Nat} {p : ObjectFile} {s : Symbol} (file : l.files[f]? = some p) (at_ : p.symbols[k]? = some s)
    (external : s.external = true) (here : s.location = .absolute ∨ ∃ i, s.location = .inside i) (weak : s.weak = false) :
    l.job.resolved.home (l.job.resolved.named s.name) = Resolved.symbolHome f s := by
  have own : l.symbol? f k = some s := by
    change (l.job.resolved.files[f]?).bind _ = _
    rw [show l.job.resolved.files[f]? = some p from file]; exact at_
  have strong : s.strong = true := by
    unfold Symbol.strong Symbol.claim
    rcases here with h | ⟨i,h⟩ <;> simp [external,h,weak]
  obtain ⟨c,mem,rfl,rfl⟩ := chosen.strong f k s own strong
  have found : l.job.resolved.chosen s.name = some c := mem
  have own : (l.job.resolved.files[c.file]?).bind (·.symbols[c.symbol]?) = some s := own
  have plain : l.job.resolved.aliased s.name = none := by
    obtain ⟨p,file,at_⟩ := Option.bind_eq_some_iff.mp own
    simp only [Resolved.aliased,found,file,at_,Option.bind_eq_bind,Option.bind_some]
    rcases here with h | ⟨i,h⟩ <;> rw [h]
  unfold Resolved.named Resolved.home
  rw [follow_self plain]
  simp only [found,own]

#print axioms strong_home

end MachoLink.Bald
