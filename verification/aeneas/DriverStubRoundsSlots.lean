import DriverStubRounds

/-! Side effects when sections.rela_iplt is absent. This is a specialization
of the Rust source to eight-byte little-endian slots. In particular the
prefix of to_le_bytes is the entire array. The generic IndexMut writer
and the enclosing Rust loop are not direct extractions. -/
open Aeneas Aeneas.Std Result DriverIpltEmit PltWriter
namespace DriverStubRounds

def slot (checked unapplied : Bool) (base : Std.U64) (j : Std.Usize) (r : Std.U64)
    (out : Image) : Result Image := do
  let i := UScalar.cast .U64 j
  let delta ← if checked then i * 8#u64 else ok (Std.U64.wrapping_mul i 8#u64)
  let pos ← if checked then base + delta else ok (Std.U64.wrapping_add base delta)
  let start := UScalar.cast .Usize pos
  if unapplied then ok out else do
    let stop ← if checked then start + 8#usize else ok (Std.Usize.wrapping_add start 8#usize)
    let (old, back) ← core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out {start, «end» := stop}
    let data ← core.slice.Slice.copy_from_slice core.marker.CopyU8 old
      (Array.to_slice (core.num.U64.to_le_bytes r))
    ok (back data)

def slotLog (unapplied : Bool) (base : Std.U64) (i : Nat) (r : Std.U64) : List Piece :=
  if unapplied then [] else [(base.val + i*8, (Apply.little 8 r.val).map (·.val))]

theorem slot_exact (checked unapplied : Bool) (base : Std.U64) (j : Std.Usize) (r : Std.U64)
    (out : Image) (room : base.val + j.val*8 + 8 ≤ out.val.length) :
    ∃ t, slot checked unapplied base j r out = ok t ∧
      view t = (slotLog unapplied base j.val r).foldl store (view out) := by
  have size := out.property
  have max : Std.Usize.max ≤ Std.U64.max := by
    rcases Std.Usize.bounds_eq with bits | bits
    · rw [bits]; scalar_tac
    · exact bits.le
  have cast : (UScalar.cast .U64 j).val = j.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    scalar_tac
  obtain ⟨d, mul, wmul, dv⟩ := Straight.times64 (UScalar.cast .U64 j) 8#u64
    (by rw [cast]; scalar_tac)
  rw [cast] at dv
  change d.val = j.val*8 at dv
  obtain ⟨pos, add, wadd, pv⟩ := Straight.plus64 base d (by omega)
  have start : (UScalar.cast .Usize pos).val = base.val + j.val*8 := by
    rw [UScalar.cast_val_eq, pv, dv]
    apply Nat.mod_eq_of_lt
    scalar_tac
  cases unapplied
  case true =>
    refine ⟨out, ?_, rfl⟩
    cases checked <;> simp [slot, mul, wmul, add]
  obtain ⟨stop, limit, wlimit, ev⟩ := Straight.plusSize (UScalar.cast .Usize pos) 8#usize
    (by rw [start]; scalar_tac)
  change stop.val = (UScalar.cast .Usize pos).val + 8 at ev
  obtain ⟨old, back, cut, copy, put⟩ := Apply.copy out
    (Array.to_slice (core.num.U64.to_le_bytes r)) (UScalar.cast .Usize pos) stop
    (by omega) (by simp [Array.to_slice, ev]) (by omega)
  refine ⟨back (Array.to_slice (core.num.U64.to_le_bytes r)), ?_, ?_⟩
  · cases checked <;>
      simp only [slot, Bool.false_eq_true, ↓reduceIte, bind_ok, mul, wmul, add, wadd,
        limit, wlimit, cut] <;> simp [copy]
  · have fits : 8 ≤ out.val.length - (base.val + j.val*8) := by omega
    unfold view
    rw [put]
    simp [slotLog, List.setSlice!, Array.to_slice, start, Apply.bytes64, Apply.little_length,
      min_eq_left fits, store, List.map_take, List.map_drop]

def slots (checked unapplied : Bool) (base : Std.U64) (rs : List Std.U64) : Side :=
  fun i out =>
    if hi : i < 2^System.Platform.numBits then
      if h : i < rs.length then slot checked unapplied base (Std.Usize.ofNatCore i hi) rs[i] out
      else fail .panic
    else fail .panic

def logAt (unapplied : Bool) (base : Std.U64) (rs : List Std.U64) (i : Nat) : List Piece :=
  if h : i < rs.length then slotLog unapplied base i rs[i] else []

/-- Discharge both side obligations from the file layout, including for
repeated resolvers. The two areas can occur in either order. -/
theorem noRela {x : Layout} {rs : List Std.U64} (h : Fits (areas x) rs.length)
    (checked unapplied : Bool) (out : Image)
    (room : (areas x).offset.val + rs.length*16 ≤ out.val.length)
    (words : x.words.offset.val + rs.length*8 ≤ out.val.length)
    (apart : x.words.offset.val + rs.length*8 ≤ (areas x).offset.val ∨
      (areas x).offset.val + rs.length*16 ≤ x.words.offset.val) :
    ∃ t, run checked x rs (slots checked unapplied x.words.offset rs) out = some (ok t) ∧
      view t = emit (areas x) (logAt unapplied x.words.offset rs) (view out) rs.length ∧
      (∀ i < rs.length, Has (view t) (copyAt (areas x) i)) ∧
      t.val.length = out.val.length := by
  refine written h checked out room ?_ _ ?_
  · intro i lt piece mem
    cases unapplied
    · simp [logAt, lt, slotLog] at mem
      subst piece
      simp only [List.length_map, Apply.little_length]
      omega
    · simp [logAt, lt, slotLog] at mem
  · intro i lt s len
    have hi := Nat.lt_of_lt_of_le lt h.count
    simp only [slots, logAt, dite_eq_left hi, dite_eq_left lt]
    simpa only [Std.Usize.ofNatCore_val_eq] using
      slot_exact checked unapplied x.words.offset (Std.Usize.ofNatCore i hi) rs[i] s
        (by rw [Std.Usize.ofNatCore_val_eq, len]; omega)

#print axioms slot_exact
#print axioms noRela
end DriverStubRounds
