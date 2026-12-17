import RelrTable

/-! The checked incremental ELF64 reader on arbitrary byte slices. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open Reader RustDecode

/-- Exhaustive outcomes, including the vector limit in Aeneas. No shape,
ordering, address validity or input length hypothesis is needed. -/
theorem decodeTotal (s : Slice Std.U8) :
    Outcome (decode.decode s) (readIncremental (bytes s)) (peak (s.val.length / 8)) :=
  table s

/-- A nonempty table can emit one address and at most 63 per later
entry. If that worst case fits in usize, the only error is Rust None. -/
theorem decodeExact (s : Slice Std.U8) (room : peak (s.val.length / 8) ≤ Std.Usize.max) :
    decode.decode s ⦃ result =>
      result.map values = readIncremental (bytes s) ∧
      ∀ v ∈ result, v.val.length ≤ peak (s.val.length / 8) ⦄ := by
  rcases decodeTotal s with ⟨result, run, exactSites, size⟩ | ⟨_, tooBig⟩
  · rw [run, WP.spec_ok]
    exact ⟨exactSites, size⟩
  · omega

theorem decodeSpec (s : Slice Std.U8) (room : peak (s.val.length / 8) ≤ Std.Usize.max) :
    decode.decode s ⦃ result =>
      result.map values =
        if s.val.length % 8 = 0 ∧ readable none (readWords 8 false (s.val.length / 8) (bytes s))
        then some (readWire 8 false (bytes s)) else none ⦄ := by
  apply WP.spec_mono (decodeExact s room)
  intro result h
  rw [h.1, incrementalSpec]
  simp only [bytes, List.length_map]

/-- On a 64-bit host the existing allocator budget suffices for the
model's length checks as well as the initial and doubled byte counts. -/
theorem decodeBudget (s : Slice Std.U8) (host : Std.Usize.max = 2^64 - 1)
    (budget : s.val.length / 8 * 512 < 2^63) :
    decode.decode s ⦃ result => result.map values = readIncremental (bytes s) ⦄ := by
  have limit := (vector_budget _ budget).2.1
  apply WP.spec_mono (decodeExact s (by omega))
  exact fun _ h => h.1

private theorem byteSlice (bs : List Nat) (valid : ∀ b ∈ bs, b < 256)
    (small : bs.length ≤ Std.Usize.max) : ∃ s : Slice Std.U8, bytes s = bs := by
  let xs := bs.attach.map fun b => UScalar.ofNatCore (ty := .U8) b.val (valid _ b.property)
  refine ⟨Slice.from xs (by simpa [xs] using small), ?_⟩
  simp [bytes, xs, List.map_map, Function.comp_def, UScalar.ofNatCore_val_eq]

/-- The bound is tight. One zero literal followed by all-ones bitmaps
attains it whenever the last exclusive cursor and the two slices fit. -/
theorem decodePeakAttained (n : Nat) (cursor : 8 + n * 504 < 2^64)
    (input : 8 * (n+1) ≤ Std.Usize.max) (room : peak (n+1) ≤ Std.Usize.max) :
    ∃ s : Slice Std.U8, s.val.length = 8 * (n+1) ∧
      (decode.decode s ⦃ result => ∃ v, result = some v ∧ v.val.length = peak (n+1) ⦄) := by
  let ws := 0 :: List.replicate n (2^64-1)
  let bs := serialize 8 false ws
  have count : ws.length = n+1 := by simp [ws]
  have len : bs.length = 8 * (n+1) := by unfold bs; rw [byteSize, count]
  obtain ⟨s, eq⟩ := byteSlice bs (validBytes _ _ _) (by omega)
  have size : s.val.length = 8 * (n+1) := by
    simpa [bytes] using (congrArg List.length eq).trans len
  have fit : ∀ x ∈ ws, x < 256 ^ 8 := by
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; decide
    · rw [(List.mem_replicate.mp h).2]; decide
  obtain ⟨good, full⟩ := dense n 8 cursor
  have matchWords : readIncremental bs = some (0 :: load 8 8 (List.replicate n (2^64-1))) := by
    rw [readIncremental, len, ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by decide : 0 < 8),
      ← count, readSerialized 8 false ws fit, checkedSpec]
    simp [ws, readable, good, load]
  refine ⟨s, size, ?_⟩
  apply WP.spec_mono (decodeExact s (by rw [size, Nat.mul_div_cancel_left _ (by decide)]; exact room))
  intro result h
  have ok := h.1
  rw [eq, matchWords] at ok
  cases result with
  | none => cases ok
  | some v =>
    refine ⟨v, rfl, ?_⟩
    have actual := congrArg List.length (Option.some.inj ok)
    simp [values, full] at actual
    simp [peak]; omega

#print axioms decodeTotal
#print axioms decodeExact
#print axioms decodeSpec
#print axioms decodeBudget
#print axioms decodePeakAttained

-- Interpret a concrete ELF64 byte stream using both translated iterator loops.
private def decodeBytes (xs : List Std.U8) (h : xs.length ≤ Std.Usize.max) :
    Result (Option (List Nat)) := do
  let places ← decode.decode (.from xs h)
  ok (places.map fun v => v.val.map UScalar.val)

private def entry (b : Std.U8) := b :: List.replicate 7 0#u8

#guard (decodeBytes [] (by scalar_tac)).reducesTo (some [])
#guard (decodeBytes [0#u8] (by scalar_tac)).reducesTo none
#guard (decodeBytes (entry 3#u8) (by simp [entry]; scalar_tac)).reducesTo none
#guard (decodeBytes (entry 8#u8 ++ entry 11#u8 ++ entry 3#u8)
  (by simp [entry]; scalar_tac)).reducesTo (some [8, 16, 32, 520])
#guard (decodeBytes (entry 8#u8 ++ entry 1#u8 ++ entry 3#u8)
  (by simp [entry]; scalar_tac)).reducesTo (some [8, 520])
#guard (decodeBytes (254#u8 :: List.replicate 7 255#u8)
  (by simp; scalar_tac)).reducesTo none

-- The highest slot uses bit 63 of the entry. Even empty padding must
-- advance the exclusive end and can reject a previously accepted literal.
#guard (decodeBytes (entry 8#u8 ++ [1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 128#u8])
  (by simp [entry]; scalar_tac)).reducesTo (some [8, 512])
#guard (decodeBytes ((246#u8 :: List.replicate 7 255#u8) ++ entry 1#u8)
  (by simp [entry]; scalar_tac)).reducesTo none

#print axioms decode.decode
end Relr.Extracted
