import WasmBodyShare

/-! The whole code section. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_code LinkBytes bald_par
open CoreLink (Codec putAll)
namespace WasmBody
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]
variable {B : Type} (inst : bodies.Bodies B) (b : B)

private theorem direct (keeps : Keeps inst b) {ks : Slice Key} {output grown : alloc.vec.Vec Std.U8} {out : alloc.vec.Vec Std.U8}
    (front : grown.val.take output.val.length = output.val)
    (run : (do
      let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) grown { start := alloc.vec.Vec.len output }
      let (r, s1) ← bodies.fill inst b ks (alloc.vec.Vec.len output) s
      let output2 := back s1
      ok (r, output2)) = ok (.Ok (), out)) :
    out.val.length = grown.val.length ∧ ∃ ts, Rows inst b output.val.length ks.val ts ∧ bytes out.val = bytes output.val ++ text ts := by
  unbind run with ⟨s, back⟩, hs
  obtain ⟨_, s_, back_⟩ := end_lent hs
  simp only [uncurry_apply_pair] at run
  unbind run with ⟨r, s1⟩, hf
  cases same run
  obtain ⟨len, ts, rows, wrote⟩ := fill_ok inst b keeps hf
  have start_ : (alloc.vec.Vec.len output).val = output.val.length := by simp
  rw [start_] at back_ s_ rows
  have out_ := back_ s1 (by rw [len, s_, List.length_drop])
  rw [front] at out_
  refine ⟨by rw [out_, List.length_append, len, s_, List.length_drop]; omega, ts, rows, ?_⟩
  rw [out_, bytes_append, wrote]

/-- **Planned functions** go to the end of the output, however many workers there are. -/
theorem code_bodies_ok (keeps : Keeps inst b) {par : Par} {ks : Slice Key} {stop : Std.Usize} {output out : alloc.vec.Vec Std.U8} {pool}
    (run : bodies.code_bodies inst par output ks stop b pool = ok (.Ok (), out)) :
    out.val.length = stop.val ∧ ∃ ts, Rows inst b output.val.length ks.val ts ∧ bytes out.val = bytes output.val ++ text ts := by
  unfold bodies.code_bodies at run
  unbind run with c, hc
  cases not_ok hc
  split at run
  · unbind run with a, ha
    simp [anyhow.__private.format_err] at run
  next low =>
  have low : output.val.length ≤ stop.val := by simpa using low
  unbind run with b1, h1
  have h1 : b1 = decide (ks.val.length = 0) := (same h1).symm
  split at run
  · next empty =>
    unbind run with c, hc
    cases not_ok hc
    split at run
    · unbind run with a, ha
      simp [anyhow.__private.format_err] at run
    next full =>
    cases same run
    rw [h1] at empty
    have full : stop.val = output.val.length := by simpa using full
    have empty : ks.val = [] := List.length_eq_zero_iff.mp (by simpa using empty)
    exact ⟨full.symm, [], by rw [empty]; trivial, by simp [text]⟩
  · unbind run with grown, hg
    obtain ⟨g, hg', g_⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 output stop 0#u8 rfl)
    cases same (hg'.symm.trans hg)
    have long : grown.val.length = stop.val := by rw [g_]; simp
    have front : grown.val.take output.val.length = output.val := by
      rw [g_]
      unfold List.resize
      rw [ite_eq_left (by omega), List.take_of_length_le low, List.take_left]
    cases pool with
    | none =>
      rw [← long]
      exact direct inst b keeps front run
    | some pool =>
    dsimp only at run
    unbind run with threads, ht
    split at run
    rotate_left
    · rw [← long]
      exact direct inst b keeps front run
    unbind run with i1, h1
    unbind run with i2, h2
    split at run
    rotate_left
    · rw [← long]
      exact direct inst b keeps front run
    unbind run with jobs, hj
    unbind run with ⟨taken, empty⟩, hm
    unfold core.mem.take at hm
    unbind hm with d, hd
    cases same hm
    simp only [uncurry_apply_pair] at run
    unbind run with r, hr
    cases r with
    | Err e => simp [residual] at run
    | Ok out' =>
    simp only [branch_ok, bind_ok] at run
    cases same run
    have hr : bodies.share inst (par.child 0) b ks (alloc.vec.Vec.len output) grown jobs = ok (.Ok out) := hr
    have start_ : (alloc.vec.Vec.len output).val = output.val.length := by simp
    obtain ⟨len, ts, rows, wrote⟩ := share_ok inst b keeps hr (by rw [start_]; omega)
    rw [start_] at rows wrote
    exact ⟨by omega, ts, rows, by rw [wrote, front]⟩

#print axioms code_bodies_ok

end WasmBody
