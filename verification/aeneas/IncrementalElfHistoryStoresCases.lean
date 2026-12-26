import IncrementalElfHistoryStores

/-! A patch, a full replacement, then two patches. The full replacement
also works from the damaged cache for which patching is impossible. -/
namespace IncrementalElf.Persisted.Sample
open Stores
set_option maxRecDepth 4096

private def one : Entry format project Nat := ⟨_,store (v := 1) (.inl rfl)⟩
private def two : Entry format project Nat := ⟨_,store (v := 2) (.inr (.inl rfl))⟩
private def three : Entry format project Nat := ⟨_,store (v := 3) (.inr (.inr rfl))⟩

private theorem reset (a : Revision Bool Unit Nat) :
    History Example.model a [Example.rev 1,Example.rev 2,Example.rev 3] [.fallback,.patch,.patch] :=
  .cons (Example.spec 1) (Example.saved 1)
    (.fallback rfl (Example.placed 1) (Example.full_ready 1).sound) Example.two_steps.1

/-- The same revision occurs twice, with a different predecessor each time. -/
theorem mixed : History model (rev 1) [rev 3,rev 1,rev 2,rev 3] [.patch,.fallback,.patch,.patch] :=
  Stores.history (entries := [three,one,two,three]) (a := Example.rev 1) (wire := pack (wire 1))
    (m := Example.model) (modes := [.patch,.fallback,.patch,.patch])
    (.cons (Example.spec 3) (Example.saved 3) (Example.patch 1 3) (reset _))
    (fun _ => ⟨Example.saved 1,one.store,rfl⟩)

theorem mixed_ready : ∀ b ∈ [rev 3,rev 1,rev 2,rev 3], Ready model b :=
  mixed.ready (fun _ => initial)

/-- A bad seal prevents every patch. A fallback needs no old read and
republishes a working image. Both following patches produce their full files.
These are unconditional checks of the history, independent of any static job. -/
theorem recovery :
    let broken := (rev 2).persist (pack damaged)
    (∀ b, ¬ Step model broken b .patch) ∧
    History model broken [rev 1,rev 2,rev 3] [.fallback,.patch,.patch] ∧
    ∀ b ∈ [rev 1,rev 2,rev 3], Ready model b := by
  have run := Stores.history (entries := [one,two,three]) (wire := pack damaged)
    (reset (Example.rev 2)) (by simp)
  exact ⟨fun _ => rejected refused,run,run.ready (by simp)⟩

/-- Even a well sealed image from one revision earlier cannot replace
the middle publication of the two consecutive patches. -/
theorem stale :
    ¬ History model (rev 1) [(rev 2).persist (rev 1).saved,rev 3] [.patch,.patch] := by
  intro run
  cases run with
  | cons _ saved _ _ =>
    have same := Option.some.inj (initial.opens.symm.trans saved.opens)
    have pieces := congrArg (fun r => r.layout.placed.map fun p => p.source.bytes) same
    exact absurd (List.cons.inj (List.cons.inj pieces).1).1 (by decide)

#print axioms mixed
#print axioms mixed_ready
#print axioms recovery
#print axioms stale
end IncrementalElf.Persisted.Sample
