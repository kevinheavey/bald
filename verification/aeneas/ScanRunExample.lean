import ScanWitnessEnd
import EvaluateSorts

/-! A run of the scan from beginning to end, on the table of `ScanWitness`: a link whose files leave no reference open. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
namespace ScanWitness
open DrainRun DrainStep ScanReplay AppendRows

private def extract : core.ops.function.FnMut Unit (Std.Usize × Option (Slice Std.U8 × bald_resolve_extract_types.WhyReferrer)) Unit :=
  ⟨⟨fun _ _ => ok ()⟩,fun _ _ => ok ((),())⟩
private def idle : bald_resolve_extract_drain.DrainState (σ := Unit) :=
  ⟨table 0#u8 0#u8,vec [],vec [],flags false false,chosen,(),nothing,none⟩
run_def scanned : bald_resolve_extract_drain.settle_in_scan_order members names extract idle () () 0#usize ()

/-- There is no turn. -/
private theorem stays {scan0 scan1 : Scan} {s0 s1 : Kept} {v k i b} (empty : ScanTurn.Held order scan0.pending [])
    (first_ : bald_resolve_extract_drain.wait_for_first_visits idle.lazy idle.chosen idle.queue.deref idle.causes.deref idle.live scan0 0#usize = ok scan1)
    (rounds : Rounds members names none () () nothing (fun t _ t' => t = t') idle.lazy ⟨idle.queue.len,idle.chosen,idle.queue,idle.causes,idle.live,scan1⟩ idle.lazy s0) :
    ¬Turn members () nothing idle.lazy s0 v k i b s1 := by
  obtain ⟨rows,each,queued⟩ := ScanFirst.first_exact _ _ _ first_
  cases (show List.Forall₂ _ [] rows from each)
  have same : scan1.pending = scan0.pending := none_queued queued rfl
  rw [← same] at empty
  suffices ∀ {t t' s s'}, Rounds members names none () () nothing (fun t _ t' => t = t') t s t' s' → ScanTurn.Held order s.scan.pending [] → s' = s by
    rw [this rounds empty]
    rintro ⟨⟨_,_,_,pop,_⟩,_⟩
    exact empty_pop empty pop
  intro t t' s s' rounds empty
  cases rounds with
  | nil => rfl
  | cons round _ =>
    cases round with
    | over turn | idle turn | refuse turn | load turn =>
      obtain ⟨⟨_,_,_,pop,_⟩,_⟩ := turn
      exact (empty_pop empty pop).elim

/-- **What `scan_run` says about this scan**: nothing waits after the first look, so there is no round, and the scan loads nothing. -/
theorem nothing_left : ∃ (scan0 scan1 : Scan) (s' : Kept), ScanTurn.Held order scan0.pending [] ∧
    bald_resolve_extract_drain.wait_for_first_visits idle.lazy idle.chosen idle.queue.deref idle.causes.deref idle.live scan0 0#usize = ok scan1 ∧
    Rounds members names none () () nothing (fun t _ t' => t = t') idle.lazy ⟨idle.queue.len,idle.chosen,idle.queue,idle.causes,idle.live,scan1⟩ idle.lazy s' ∧
    s'.flags.val = [true,false,false] := by
  obtain ⟨scan0,scan1,s',none_,_,first_,rounds,flags,_⟩ := ScanStart.scan_run (members := members) (names := names) (m := ()) (rename := ()) (raise := fun t _ t' => t = t') (extract := extract) (d := idle) order
    (fun empty first_ rounds turn _ => (stays empty first_ rounds turn).elim) (fun _ _ _ h => by simp [ServeScan.listOf,idle] at h) (fun _ => rfl) scanned_run
  exact ⟨scan0,scan1,s',none_,first_,rounds,by rw [← flags]; decide⟩

#print axioms nothing_left
end ScanWitness
