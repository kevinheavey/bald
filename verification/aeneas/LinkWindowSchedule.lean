import LinkWindowHistory
import LinkPatchSchedule

/-! For disjoint destinations the order of the workers does not enter
the result. Connect the extracted slice program to the pre-mutation
capture and to the complete file of the accepted publication. -/
namespace LinkPatch.Extracted
open Relr Relr.Store LinkObjects.Observed LinkHistoryNative

theorem interleaving {old data out : ByteArray} {ops : List LinkPatch.Copy}
    (verified : Parallel.Result old data out ops) :
    requests data old.size = .ok (ops.flatMap LinkPatch.Copy.writes) ∧
    ∀ ws, requests data old.size = .ok ws →
      ∀ stride schedule, List.Perm schedule (splitAll stride ws) →
        ByteStore.batch old schedule = some out := by
  have exact : requests data old.size = .ok (ops.flatMap LinkPatch.Copy.writes) := by
    rw [requests_eq,verified.serial]
  refine ⟨exact,?_⟩
  intro ws read stride schedule ran
  rw [exact] at read
  cases read
  exact verified.schedule ran

/-- Applicable to both static and dynamic histories. Neither equality
of unrelocated and installed bytes nor a valid predecessor ELF is needed. -/
theorem replay {last old data out} {ops : List LinkPatch.Copy}
    (made : Produced last .patch (.patch old data) out)
    (read : readPlan data old.size = .ok ops) (ok : Parallel.prepare old.size ops) :
    last = some old ∧ Parallel.run old data = .ok out ∧
      Parallel.Result old data out ops := by
  cases made with
  | patch before serial wrote =>
    obtain ⟨b,ran,proof⟩ := Parallel.total old read ok
    rw [proof.serial] at serial
    cases serial
    rw [proof.wrote] at wrote
    cases wrote
    exact ⟨before,ran,proof⟩

theorem parallel_publication {last v r record old data notes cache side file}
    (c : Publication last v r record .patch (.patch old data) notes cache side file)
    {ops : List LinkPatch.Copy} (read : readPlan data old.size = .ok ops)
    (ok : Parallel.prepare old.size ops) :
    last = some old ∧ Parallel.run old data = .ok file ∧
    ∃ ws fs, requests data old.size = .ok ws ∧ c.Fields fs ∧
      ∀ stride schedule, List.Perm schedule (splitAll stride ws) →
        ByteStore.batch old schedule = some file ∧
        ∀ f ∈ fs, Supplies (Elf.bytes old) schedule f := by
  obtain ⟨before,ran,result⟩ := replay c.writes read ok
  obtain ⟨fs,fields,valid⟩ := c.fields
  have extracted := (interleaving result).1
  refine ⟨before,ran,_,fs,extracted,fields,?_⟩
  intro stride schedule perm
  have made := (interleaving result).2 _ extracted stride schedule perm
  refine ⟨made,?_⟩
  intro f mem
  rw [supplies_iff,← (ByteStore.batchExact _ _ _ made).2]
  exact valid.2 f mem

end LinkPatch.Extracted

#print axioms LinkPatch.Extracted.interleaving
#print axioms LinkPatch.Extracted.replay
#print axioms LinkPatch.Extracted.parallel_publication
