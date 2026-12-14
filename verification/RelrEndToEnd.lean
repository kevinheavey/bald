import RelrDirectory

/-!
A single refinement theorem for existing ELF64 little-endian tables.
The physical executions can independently choose their worker schedule,
rescan the directory from the beginning after every attempt, or operate
on virtual addresses. The prediction consumes only logical requests.
-/
namespace Relr.EndToEnd

open History Refinement Store FileHistory MappedHistory Directory

theorem publication (d : Map) (ok : check 8 d) (z : Region) (s : Disk)
    (vis : Visible 8 false d s) (present : s.present) (tag : Tagged z (layout d) s.bytes)
    (space : Reserved z (layout d)) (plan : Decisions.Plan)
    (valid : Decisions.Valid 8 plan) (covered : Covered (layout d) plan)
    (start : reopen 8 false (direct d) (image d s) = Decisions.render 8 false plan)
    (rs : List Request) (allowed : ∀ r ∈ rs, permitted 8 d r ∧ Keeps z (layout d) r) :
    let forecast := Decisions.forecast 8 false plan (rs.map (command 8 (layout d)))
    let writes := forecastWrites 8 false (layout d) plan rs
    let last := forecast.1
    ∃ final : Disk,
      runRaw z d.segments d.size d.fields s.bytes rs = some (final.bytes, forecast.2) ∧
      Directory.parse z d.segments d.size d.fields final.bytes =
        some (layout d, Decisions.render 8 false last) ∧
      execute 8 false (direct d) (image d s) rs = (image d final, forecast.2) ∧
      (∀ choose, scheduledRun 8 false (layout d) choose 0 s rs = some (final, forecast.2) ∧
        ∀ p, events p (trace 8 false (layout d) choose 0 s rs) = events p writes) ∧
      (∀ p, final.bytes p = (events p writes).getLast?.getD (s.bytes p)) ∧
      (∀ p, (visits 8 false (direct d) (image d final)).count p =
        if p ∈ last.sites then 1 else 0) ∧
      ∀ bias, let loaded := loadFile 8 false (direct d) bias (image d final)
        virtual d (loadFile 8 false (layout d) bias final) = loaded ∧
        memory 8 false (direct d) loaded = freshLoader 8 bias (freshInitial last.sites last.words) := by
  have width : 8 = (4 : Nat) ∨ 8 = 8 := .inr rfl
  have safe := safe_of_check ok
  have permits := fun r hr => (allowed r hr).1
  have ready := fun r hr => ready_of_permitted ok r (permits r hr)
  have prior := (reopen_virtual ok false vis).symm.trans start
  have vm := MappedHistory.history_loader width ok false s vis plan valid covered start rs permits
  obtain ⟨same, _, _, _, _, counts⟩ := vm 0
  obtain ⟨raw, cold⟩ := runRaw_exact ok vis present tag space rs allowed
  obtain ⟨reports, opened, _, _⟩ :=
    FileHistory.history_loader width safe false s plan valid covered prior rs ready 0
  refine ⟨(execute 8 false (layout d) s rs).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [raw, reports]
  · rw [cold, opened]
  · rw [← same, reports]
  · intro choose
    refine ⟨?_, trace_events width safe false choose 0 s plan valid prior rs ready⟩
    rw [scheduled_exact safe false choose 0 s rs ready, ← reports]
  · exact byte_exact width safe false s plan valid prior rs ready
  · rw [← same] at counts
    exact counts
  · intro bias
    obtain ⟨_, _, _, mapped, loaded, _⟩ := vm bias
    rw [← same] at mapped loaded
    exact ⟨mapped, loaded⟩

end Relr.EndToEnd
