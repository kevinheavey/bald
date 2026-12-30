import MachoTargets

/-! Which sections of a link Bald fills in, each as a job of its own. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
namespace MachoRelocJobs
open MachoTargets (Sect)
set_option linter.unusedSimpArgs false

/-- **A section is a job** if it has relocations, bytes in the file and a place that isn't another's. -/
theorem job_is {outs : Slice bald_macho_core.OutSec} {places : bald_macho_core.MachoPlacements} {folds : bald_macho_folds.Folds} {atom : bald_macho_ids.AtomId} {s : Sect}
    {o : Option bald_macho_core.Placement} (placed : bald_macho_core.MachoPlacements.get places atom = ok o)
    (inside : ∀ p ∈ o, ∃ out, outs.val[p.out_sec.val]? = some out) :
    ∃ r, job outs places folds atom s = ok r ∧ ∀ p, r = some p ↔
      o = some p ∧ (∀ out, outs.val[p.out_sec.val]? = some out → out.zerofill = false) ∧ s.relocs.val ≠ [] ∧ folds atom = false := by
  unfold job
  simp only [placed,bind_ok]
  cases o with
  | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],by simp⟩
  | some p =>
    obtain ⟨out,at_⟩ := inside p rfl
    have index : Slice.index_usize outs (UScalar.cast .Usize p.out_sec) = ok out := MachoTargets.at_slice (by rw [MachoTargets.wide]; exact at_)
    simp only [core.option.Try.branch,bald_macho_ids.OutputSectionId.index,bind_ok,index,bald_macho_folds.Folds.contains_key]
    have here : (∀ out', outs.val[p.out_sec.val]? = some out' → out'.zerofill = false) ↔ out.zerofill = false :=
      ⟨fun all => all out at_,fun one out' at' => Option.some.inj (at_.symm.trans at') ▸ one⟩
    have empty : alloc.vec.Vec.is_empty s.relocs = ok (decide (s.relocs.val = [])) := by
      simp [alloc.vec.Vec.is_empty,List.isEmpty_iff]
    simp only [empty,bind_ok]
    refine ⟨if out.zerofill = false ∧ s.relocs.val ≠ [] ∧ folds atom = false then some p else none,?_,fun p' => ?_⟩
    · cases z : out.zerofill <;> by_cases e : s.relocs.val = [] <;> cases f : folds atom <;> simp [e]
    · split
      · rename_i all
        constructor
        · rintro ⟨⟩; exact ⟨rfl,here.mpr all.1,all.2⟩
        · exact fun h => h.1
      · rename_i no
        constructor
        · nofun
        · rintro ⟨⟨⟩,all,more⟩; exact absurd ⟨here.mp all,more⟩ no

#print axioms job_is

end MachoRelocJobs
