import Lean
import LinkHistoryArchBytes
import LinkPatchCutPlan

namespace LinkHistoryArch
open LinkPlan LinkObjects LinkReference LinkPatch Relr.Elf

/-- Checking the deletion record and settling the fresh job use the
same complete fixup list, including alignment rows that need no
optional instruction edit. -/
theorem fresh_output {p : Arch.InputPlan} {s : RiscV.Solution} (ok : solve p = .ok s) :
    RiscV.settle p.arch.ialign p.job p.rows
      (p.rows.filterMap (RiscV.candidate p.job p.rows false)) = .ok s.output := by
  obtain ⟨_,_,chosen⟩ := bind_read ok
  unfold RiscV.settle
  rw [chosen]
  rfl

/-- At any patched occurrence the earlier publication, the Rust
comparison and the whole resulting writer plan agree. For each byte
that remains, both loaders return the producer's value at the same
entry-relative address, including on a skipped comparison. -/
theorem publication {initial final : Option ByteArray} {pre post : List Sample}
    {obj rest old raw data file fresh}
    (ok : replay initial (pre ++ ⟨obj,rest,.patch old raw data,file,fresh⟩ :: post) = .ok final) :
    pre.foldl advance initial = some old ∧
    ∃ p j l r, prepare ⟨obj,rest,.patch old raw data,file,fresh⟩ = .ok p ∧
      Equivalent p file fresh j l ∧ parse old raw = .ok r ∧ Matched p obj old raw r ∧
      Relax.Verified old data r.body file ∧ r.body.src.base = (atId l r.index).file ∧
      ∀ i, (h : i < r.body.src.input.length) → protectedAt r.body.cuts i = false →
        let pos := i - Relax.removed r.body.cuts i
        Same file fresh (atId l r.index) (atId (layout j) r.index) pos
          (if protectedAt r.body.src.windows i then bytes old (r.body.src.base+pos)
           else r.body.src.input[i]) := by
  obtain ⟨p,j,l,ready,eq,produced⟩ := every_edit ok
  cases produced with
  | patch prior parsed source made base =>
    exact ⟨prior,p,j,l,_,ready,eq,parsed,source,made,base,fun _ => byte eq source made base⟩

run_cmd do
  for name in [``fresh_output, ``every_edit, ``Equivalent.read, ``publication, ``Relax.Verified.extent,
      ``Relax.Verified.skipped, ``Relax.outside, ``Relax.Cursor.observed] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkHistoryArch
