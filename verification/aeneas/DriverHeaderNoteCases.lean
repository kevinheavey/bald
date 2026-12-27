import DriverHeaderNote
import DriverGnuDomainExamples

namespace DriverHeaderNote.Controls
open Aeneas Aeneas.Std Result bald_output_notes
open LinkReference LinkReference.Equivalence DriverGnuDomain BaldStage
open DriverPositiveExample DriverDeliveredHeaders LinkRoutes

private def args := argv true ["a.o","b.o"]
private def state := DriverStripParity.state true ["a.o","b.o"]
private def config : Settings :=
  ⟨state.job.options.start.bytes,state.job.options.forced.map (·.bytes),
    state.job.options.definitions.map (fun a => (a.name.bytes,a.value)),state.job.gc,
    state.job.frameHeader,state.job.finish,args⟩

/-- The actual caller and provider in the GNU domain, with a changed
SHA-1 request rejected at the SameOptions projection. -/
theorem pair :
    (inv.interpret args : CoreLink.Snapshot _).run PC.files = .ok state ∧
    SameOptions config state.job ∧ config.finish.buildId = none ∧
    ¬ SameOptions {config with finish.buildId := some .sha1} state.job := by
  have dom : Domain PC.files args := pc
  have run : (inv.interpret args : CoreLink.Snapshot _).run PC.files = .ok state := by
    unfold args
    rw [DriverStripParity.parsed dom]
    rfl
  have same : SameOptions config state.job := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨run,same,(options dom run same).1,fun changed => ?_⟩
  have bad : some LinkFinish.BuildId.sha1 = none := (options dom run changed).1
  contradiction

private def slot : NoteBytes.Section :=
  { «name» := Slice.new _, flags := 2#u64, sh_type := 7#u32, script_command := none,
    align := 4#u64, size := 64#u64, entsize := 0#u64, addr := 0#u64, lma := 0#u64,
    offset := 256#u64, rank := 0#u16, mbind_node := 0#u16, inputs := 0#u8,
    script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

private def layout : NoteLayout :=
  ⟨false,.from [slot] (by simp; scalar_tac),none,none,none,none,none,.X86_64⟩

private def own : Slice NoteBytes.Own := .from [(0#u32,8#u64,40#u64)] (by simp; scalar_tac)

private def changed : NoteLayout := {layout with build_id := some ⟨0#u32,20#usize⟩}

variable (σ : Type) [Foreign σ]

theorem unchanged :
    ∃ ps, notes (σ := σ) layout own = ok ps ∧ noteStores ps.val = [] ∧
      write ⟨#[17,41,99]⟩ (noteStores ps.val) = ⟨#[17,41,99]⟩ :=
  ⟨_,empty σ ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl own,rfl,rfl⟩

theorem changedRequest :
    ∃ ps q, notes (σ := σ) changed own = ok ps ∧ ps.val = [q] ∧
      q.2.val = NoteBytes.idHead 20 ∧ noteStores ps.val ≠ [] := by
  have here : NoteBytes.Here changed own.val 0#u32 := by
    refine ⟨slot,rfl,?_⟩
    change 256 + 8 ≤ Usize.max
    scalar_tac
  have file : ∀ x, changed.outsecs.val[NoteBytes.number 0#u32]? = some x → x.sh_type.val ≠ 8 := by
    intro x e
    change some slot = some x at e
    cases e
    change 7 ≠ 8
    decide
  obtain ⟨ps,q,run,one,head⟩ := requested σ (l := changed) ⟨rfl,rfl,rfl,rfl,rfl⟩ own
    (v := ⟨0#u32,20#usize⟩) rfl (by simp) here file
  refine ⟨ps,q,run,one,head,?_⟩
  rw [one,noteStores,List.flatMap_cons,octets,head]
  exact List.cons_ne_nil _ _

#print axioms pair
#print axioms unchanged
#print axioms changedRequest
end DriverHeaderNote.Controls
