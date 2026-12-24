import LinkCrel
open LinkCrel
example (b : ByteArray) (s : Nat) (sg : Bool) r (h : leb b s sg = .ok r) : False := by
  unfold leb at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] at h
  norm_num [List.range'] at h
  trace_state
  sorry
