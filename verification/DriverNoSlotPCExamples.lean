import DriverNoSlotPC
import DriverPositiveExample

/-! The same two objects and driver invocation as the acceptance witness.
The controls change only the selected input tables, leaving atoms alone. -/
namespace LinkReference.Equivalence.DriverNoSlotPC.Examples
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample.PC (program files own bfd)
open DriverRouteEvidence.Witness (args)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def allKept : Section → Bool := fun _ => true

/-- Count the original rows that Enough quantifies over after growth. -/
theorem live :
    (program.grown []).atoms.toList.flatMap (fun a =>
      (Slots.source (program.grown []) a).relocs.toList.map fun r =>
        (a.file,a.data.index,r.offset,r.code,r.symbol,r.addend)) = [(0,1,3,2,2,-4)] ∧
    program.link.place (program.link.key 0 2) = .inside 1 1 0 := by
  exact ⟨by kernel_rfl, by kernel_rfl⟩

theorem accepted :
    AsksSystemFor (.driver "ld.bfd") files args program ∧
    referenceFor (.driver "ld.bfd") files args = some own ∧ ¬ Excused program ∧
    program.allows [] = true ∧ Slots.Enough (program.grown []) {} unchanged allKept :=
  ⟨bfd.1, bfd.2.1, bfd.2.2, by kernel_rfl, noSlots (by kernel_rfl)⟩

private noncomputable def edit (i : Nat) (change : ObjectFile → ObjectFile) : Selection :=
  let l := program.link
  let src := l.source
  {program with link := {l with source := {src with files := src.files.modify i change}}}

private noncomputable def got : Selection :=
  edit 0 fun f => {f with sections := f.sections.modify 1 fun d =>
    {d with relocs := d.relocs.modify 0 fun r => {r with code := 9}}}

private noncomputable def resolver : Selection :=
  edit 1 fun f => {f with symbols := f.symbols.modify 1 fun sym => {sym with kind := 10}}

/-- Establish actual failure of the empty-slot spec on a present row. -/
private theorem rejected (p : Selection) (bad : (p.atoms.toList.any fun a =>
    0 < (Slots.source p a).relocs.size && !Slots.serves p {} unchanged a 0) = true) :
    ¬ Slots.Enough p {} unchanged allKept := by
  obtain ⟨a, mem, row⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at row
  intro ok
  exact Bool.noConfusion (row.2.symm.trans (ok a (Array.mem_toList_iff.mp mem) rfl 0 row.1))

theorem gotPCRel : covers got allKept = false ∧ ¬ Slots.Enough got {} unchanged allKept :=
  ⟨by kernel_rfl, rejected _ (by
    simp only [Slots.serves, Slots.addressed, Slots.reached, Slots.stands,
      Std.HashSet.contains_empty, Std.HashMap.getElem?_empty]
    kernel_rfl)⟩

theorem ifunc : covers resolver allKept = false ∧ ¬ Slots.Enough resolver {} unchanged allKept :=
  ⟨by kernel_rfl, rejected _ (by
    simp only [Slots.serves, Slots.addressed, Slots.reached, Slots.stands,
      Std.HashSet.contains_empty, Std.HashMap.getElem?_empty]
    kernel_rfl)⟩

#print axioms live
#print axioms accepted
#print axioms gotPCRel
#print axioms ifunc
end LinkReference.Equivalence.DriverNoSlotPC.Examples
