import DriverNoGotAlias
import DriverPositiveExample

/-! The real PC32 write and controls on the same opened bytes. -/
namespace LinkReference.Equivalence.DriverNoGotAlias.Examples
open SystemLink SystemLink.Meaning
open DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- Inspect present source rows and the displacement read from the output. -/
theorem live :
    (case.present.flatMap fun (i,base) => (case.data i).relocs.toList.map fun r =>
      (base,r.offset,r.code,r.symbol,r.addend,case.number (base+r.offset) 4)) =
      [(0x401000,3,2,2,-4,some 1)] := by cbv

theorem direct : Relative case := by
  apply ofCovers (kept := fun _ => true)
  · decide_cbv
  · exact fun _ _ => rfl

/-- Construct Contents without the example's precomputed slots verdict. -/
theorem delivered :
    referenceFor (.driver "ld.bfd") files args = some own ∧
    File.open own places.startup = .ok opened ∧
    Delivers .contents ⟨program.grown [],ofLayout image program view own,opened⟩ := by
  refine ⟨bfd.2.1,opens_own,?_⟩
  rw [layout_same,case_is]
  have empty : case.places.startup = some ((places.startup.getD (0,0)).1,
    (places.startup.getD (0,0)).1) := by decide_cbv
  exact (contents (c := case) opens_own empty direct ok_sections ok_routines ok_edges
    ok_featured ok_resolvers ok_guarded).delivers opens_own empty

/-- Interpret the existing displacement as GOTPCREL to the ELF entry
word. That word already holds the address of symbol 1 (_start).
Only the input relocation changes, leaving the atom's copy intact. -/
private noncomputable def got : Case :=
  let p := case.program
  let l := p.link
  let src := l.source
  let files := src.files.modify 0 fun f => {f with sections := f.sections.modify 1 fun d =>
    {d with relocs := d.relocs.modify 0 fun r =>
      {r with code := 9, symbol := 1, addend := 0x401004 - 0x400018}}}
  {case with program := {p with link := {l with source := {src with files}}}}

/-- Move a.o's writable .data over the prospective word. These are
controls of one condition, not claims that the edited layouts link. -/
private noncomputable def overlap (c : Case) : Case :=
  {c with places := {c.places with base := c.places.base.insert (0,3) 0x400018}}

theorem gotRule : ¬ Relative got := by
  have hit : (got.present.any fun row =>
      (got.data row.1).relocs.toList.any fun r => r.code == 9) = true := by decide_cbv
  obtain ⟨⟨i,base⟩,here,uses⟩ := List.any_eq_true.mp hit
  obtain ⟨r,mem,code⟩ := List.any_eq_true.mp uses
  intro rows
  obtain ⟨rule,known,rel⟩ := rows i base here r (Array.mem_toList_iff.mp mem)
  rw [beq_iff_eq.mp code] at known
  cases known
  contradiction

/-- The same overlap is harmless for PC32. GOTPCREL alone is also
accepted by this check until the writable section aliases its word. -/
theorem contrast :
    got.number 0x400018 8 = some 0x401000 ∧
    got.slots = true ∧ (overlap got).slots = false ∧ (overlap case).slots = true := by
  decide_cbv

theorem rejected : ¬ Delivers .contents (overlap got) := by
  intro h
  have ok := h ("GOT words",(overlap got).slots) (by simp [Case.conditions])
    (by change owner "GOT words" = .contents; decide)
  exact Bool.false_ne_true (contrast.2.2.1.symm.trans ok)

#print axioms gotRule
#print axioms rejected
#print axioms live
#print axioms direct
#print axioms delivered
#print axioms contrast
end LinkReference.Equivalence.DriverNoGotAlias.Examples
