import WasmReserve

/-! The published data end for a room-enabled image remains valid across
both outcomes of the patch, including zero-length aligned additions. -/
open Aeneas Aeneas.Std Result extent
namespace Wasm.Room

private theorem restored (occupied heap : Std.U64) (d : DataExtent)
    (run : DataExtent.restore occupied heap = ok (some d)) :
    d.occupied = occupied ∧ d.occupied.val ≤ d.reserved.val := by
  unfold DataExtent.restore core.bool.Bool.then_some at run
  split at run
  · simp at run
    subst d
    exact ⟨rfl,by scalar_tac⟩
  · simp at run

theorem initial (start occupied limit : Std.U64) (d : DataExtent)
    (image : DataExtent.for_image start occupied limit = ok (some d)) :
    d.occupied = occupied ∧ d.occupied.val ≤ d.reserved.val := by
  obtain ⟨r,run,_⟩ := result
    (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec
      (core.num.U64.saturating_sub occupied start))
  cases r with
  | Err _ =>
    simp [DataExtent.for_image,lift,run,core.result.Result.ok,core.option.Try.branch,
      core.option.FromResidual.from_residual] at image
  | Ok len =>
    simp only [DataExtent.for_image,lift,bind_ok,run,core.result.Result.ok,core.option.Try.branch] at image
    cases h : checked_span len with
    | ret sz =>
      rw [h,bind_ok] at image
      cases sz with
      | none => simp [core.option.FromResidual.from_residual] at image
      | some n =>
        cases add : Std.U64.checked_add start (UScalar.cast .U64 n) with
        | none => simp [add,core.option.FromResidual.from_residual] at image
        | some next =>
          cases mul : Std.U64.checked_next_multiple_of next 16#u64 with
          | none => simp [add,mul,core.option.FromResidual.from_residual] at image
          | some finalEnd =>
            simp only [add,mul,bind_ok] at image
            exact restored occupied _ d image
    | vis => simp [h] at image
    | div => simp [h] at image

theorem publication (start occupied limit : Std.U64) (d : DataExtent)
    (image : DataExtent.for_image start occupied limit = ok (some d))
    (p : Std.U32) (size : Std.U64) :
    DataExtent.impl.occupied d = ok occupied ∧
    DataExtent.impl.reserved d = ok d.reserved ∧
    occupied.val ≤ d.reserved.val ∧
    published_data_end occupied d.reserved false = ok occupied ∧
    published_data_end occupied d.reserved true = ok d.reserved ∧
    DataExtent.reserve_aligned d p size ⦃ r =>
      let base := aligned occupied.val p.val
      let next := base + size.val
      r.2.reserved = d.reserved ∧
      if p.val < 64 ∧ next ≤ d.reserved.val then
        ∃ address, r.1 = some address ∧ address.val = base ∧
          r.2.occupied.val = next ∧ r.2.occupied.val ≤ d.reserved.val
      else r.1 = none ∧ r.2.occupied = occupied ⦄ := by
  obtain ⟨init,order⟩ := initial start occupied limit d image
  subst occupied
  refine ⟨rfl,rfl,order,rfl,rfl,?_⟩
  obtain ⟨r,run,h⟩ := result (reserve d p size)
  rw [run,WP.spec_ok]
  unfold Reservation at h
  dsimp only at h ⊢
  split at h
  · rename_i fits
    obtain ⟨a,hit,addr,advanced,bound,same⟩ := h
    rw [ite_eq_left fits]
    exact ⟨same,a,hit,addr,advanced,bound⟩
  · rename_i miss
    rw [ite_eq_right miss,h]
    exact ⟨rfl,rfl,rfl⟩

#print axioms initial
#print axioms publication
end Wasm.Room
