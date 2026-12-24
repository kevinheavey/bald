import FrameCollect
import FrameRuns

/-! The records that Bald's collector places pass the check that allows threads to share `.eh_frame`. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_collect.bald_layout_script_types
namespace FrameShared

/-- Offset and length of the records, which are copied without a rewrite. -/
def spans (length : Frag → Std.U64) (fs : List Frag) : FrameRuns.Spans := fs.map fun f => (f.out_off,length f)

theorem fits (length : Frag → Std.U64) (same : ∀ f, (length f).val = f.len.val) (size : Nat) (small : size < 2^64) :
    ∀ (fs : List Frag) (at_ stop : Nat), FrameCollect.Tight at_ fs stop → stop ≤ size → FrameRuns.Fits size at_ (spans length fs)
  | [], at_, stop, t, le => by cases t; exact le
  | f :: fs, at_, stop, t, le => by
    have rest := fits length same size small fs _ _ t.2 le
    have bound := rest.bound
    have is := t.1
    have len := same f
    refine ⟨by simp only; omega,by simp only; omega,?_⟩
    simp only [is,len]
    exact rest

/-- **The check accepts every plan of the collector.** `run_exact` then describes each run. -/
theorem accepted {R : Type} {inst : bald_eh_frame_runs.Records R} {records : R} {p : bald_eh_frame_collect.Placed} (kept : FrameCollect.Kept p)
    (length : Frag → Std.U64) (same : ∀ f, (length f).val = f.len.val)
    (lists : FrameRuns.Lists inst records (spans length p.frags.val)) :
    bald_eh_frame_runs.in_order inst records p.size = ok true ∧ FrameRuns.Fits p.size.val 0 (spans length p.frags.val) := by
  have all := fits length same p.size.val (by scalar_tac) _ _ _ kept.tight (Nat.le_refl _)
  exact ⟨by rw [FrameRuns.in_order_exact lists,decide_eq_true all],all⟩

#print axioms accepted
end FrameShared
