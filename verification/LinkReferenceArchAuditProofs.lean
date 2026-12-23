import LinkReferenceArchAudit
import LinkReferenceArchOutput

/-! Certification after placement recovery. The recovered addresses and
widths have no trusted status. Check the static loader contract and read
every re-encoded field from the external image's own load segments. -/
namespace LinkReference.Arch.Audit
open LinkObjects LinkPlan LinkLayout LinkResolve Relr.Elf Relr.Mapping

theorem plt_alternatives (j l) (r : Fixup) (raw) :
    let delta := r.addend - r.place j l
    let actual := pltRow j l r raw
    actual = r ∨
      (r.code = 59 ∧ RiscV.unresolvedWeak j r ∧
       -2147483648 ≤ delta ∧ delta < 2147483648 ∧
       raw = (delta % 4294967296).toNat ∧
       actual.place j l = r.place j l ∧
       actual.destination j l - actual.place j l = delta) := by
  dsimp only [pltRow]
  split
  · rename_i accepted
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at accepted
    obtain ⟨⟨⟨code,weak⟩,lo,hi⟩,bits⟩ := accepted
    refine .inr ⟨code,weak,lo,hi,bits,rfl,?_⟩
    simp [Fixup.destination,Fixup.winner,Fixup.key,Fixup.withBase,Fixup.place]
  exact .inl rfl

theorem check_iff (p : InputPlan) (l : Layout) (b : ByteArray) (j : Job) :
    check p l b = .ok j ↔
      materialize p.job p.rows (encode p l b) = .ok j ∧ Accepts p.arch j l b := by
  unfold check
  cases h : materialize p.job p.rows (encode p l b) with
  | error => simp [Bind.bind,Except.bind]
  | ok k =>
    simp only [Bind.bind,Except.bind,Except.pure,pure,Except.ok.injEq]
    split
    · rename_i ok
      simp only [Except.ok.injEq]
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,validateAt_iff,and_assoc] at ok
      exact ⟨fun eq => eq ▸ ⟨rfl,ok⟩,fun h => h.1⟩
    · rename_i bad
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,validateAt_iff,and_assoc] at bad
      constructor
      · intro h
        cases h
      · rintro ⟨rfl,ok⟩
        exact False.elim (bad ok)

variable {p : InputPlan} {b : ByteArray} {stripped : Bool} {j : Job} {l : Layout}

theorem accepted (ok : Arch.audit p b stripped = .ok (j,l)) :
    Accepts p.arch j l b ∧
    ∃ input rs, Infer.locate p b stripped = .ok (input,rs,l) ∧
      materialize input rs (encode {p with job := input, rows := rs} l b) = .ok j := by
  obtain ⟨⟨input,rs,k⟩,found,next⟩ := bind_read ok
  obtain ⟨_,_,next⟩ := bind_read next
  obtain ⟨_,_,next⟩ := bind_read next
  obtain ⟨out,pass,done⟩ := bind_read next
  cases done
  obtain ⟨enc,contract⟩ := (check_iff ..).mp pass
  exact ⟨contract,_,_,found,enc⟩

theorem loaded (ok : Arch.audit p b stripped = .ok (j,l)) :
    ∃ input rs, Infer.locate p b stripped = .ok (input,rs,l) ∧
      ∀ r ∈ rs, ∃ writes, encode {p with job := input, rows := rs} l b r = .ok writes ∧
        ∀ s ∈ writes,
          let f := place l (oracle j.source.input) s
          mapRange (segments b) b.size f.place f.width = some f.file ∧
          memory b f.place f.width = f.write.bytes.map some := by
  obtain ⟨⟨scope,mapping,_,_,valid⟩,input,rs,found,out⟩ := accepted ok
  obtain ⟨_,_,encoded⟩ := materialized out
  refine ⟨_,_,found,?_⟩
  intro r row
  obtain ⟨ws,enc,live⟩ := encoded r row
  refine ⟨_,enc,?_⟩
  intro s mem
  exact housed_field mapping mapping.2.2.2.2 scope (live s mem)
    (valid.valid.2 _ (valid.field (live s mem)))

/-- A fresh full write with the recovered placement and encodings agrees
on every live field, including ordinary literals and GOT pointers. -/
theorem rebuilt (ok : Arch.audit p b stripped = .ok (j,l)) :
    ∃ ref, rebuild j.source l b.size = some ref ∧ ref.layout = l ∧
      Agree j.source (observed j.source l b) ref := by
  have correct := (accepted ok).1.2.2.2.2
  have allowed := correct.valid.1
  rw [correct.fields] at allowed
  change Allowed b.size (plan j.source l (oracle j.source.input)) at allowed
  have placed : covered j.source l := correct.placed
  have existsRef : (rebuild j.source l b.size).isSome := by
    simp [rebuild, LinkLayout.fresh, publish, allowed, guard, placed]
  obtain ⟨ref,wrote⟩ := Option.isSome_iff_exists.mp existsRef
  refine ⟨ref,wrote,?_,agree correct (rebuild_correct correct.resolved wrote)⟩
  simp [rebuild, LinkLayout.fresh, publish, allowed, guard, placed] at wrote
  rw [← wrote]

end LinkReference.Arch.Audit

namespace LinkReference.Arch.Infer
open LinkObjects LinkObjects.Hints

/-- An accepted script replay preserves the independently discovered
addresses. If the script supplied more addresses, measuring at precisely
the final addresses must reproduce the chosen instruction and frame layout. -/
theorem replayed {p v shape prior fuel final found}
    (ok : replay p v shape prior fuel = .ok (final,found))
    (init : prior = [] ∨ ∃ more,
      measured p {v with known := v.known ++ prior} = .ok (shape,more)) :
    found = v.known ++ missing v final.job ∧
    (missing v final.job = [] ∨ ∃ more, measured p {v with known := found} = .ok (final,more)) := by
  induction fuel generalizing shape prior with
  | zero => cases ok
  | succ n ih =>
    rw [replay] at ok
    dsimp only at ok
    split at ok
    · rename_i eq
      cases ok
      rw [beq_iff_eq.mp eq]
      exact ⟨rfl,init⟩
    obtain ⟨⟨next,more⟩,step,done⟩ := bind_read ok
    exact ih done (.inr ⟨more,step⟩)

end LinkReference.Arch.Infer
