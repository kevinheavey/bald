import LinkPatchCompared
import LinkHistoryFootprint

/-! The decision trace is an additional witness for an observed patch.
The publication must be the result of both programs, including fields
whose containing section generated no operations. -/
namespace LinkPatch.Decision
open LinkHistoryNative Relr Relr.Store

theorem publication {last v r record old data notes cache side file raw flags out}
    (c : Publication last v r record .patch (.patch old data) notes cache side file)
    (made : run old raw flags data = .ok out) :
    last = some old ∧ out = file ∧ ∃ src fs,
      Verified old raw flags data file src ∧ c.Fields fs ∧
      (∀ f ∈ fs, Supplies (Elf.bytes old) (select (Elf.bytes old) src) f) ∧
      ∀ f ∈ fs, Supplies (Elf.bytes old) (full src) f := by
  obtain ⟨xs,ok⟩ := sound made
  cases c.writes with
  | patch prior plan wrote =>
    rw [ok.validated] at plan
    cases plan
    rw [ok.wrote] at wrote
    cases wrote
    obtain ⟨fs,fields,valid⟩ := c.fields
    refine ⟨prior,rfl,xs,fs,ok,fields,?_,?_⟩
    · intro f h
      rw [supplies_iff,← (ByteStore.batchExact _ _ _ ok.wrote).2]
      exact valid.2 f h
    · intro f h
      rw [supplies_iff,full,← ok.whole.contents]
      exact valid.2 f h

end LinkPatch.Decision
