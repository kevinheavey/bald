import RelrEncode
import RelrLayout
import RelrFile

/-! Compose the extracted encoder, layout decision and writer on successive
placements. Layout supplies section dimensions and sites at each attempt. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open History

structure Placement where
  sites : Slice Std.U64
  offset : Std.U64
  bytes : Std.U64
  otherFit : Bool

def canonicalWords (size : WordSize) (p : Placement) :=
  Relr.encode (wordBytes size).val (canonical (p.sites.val.map UScalar.val))

def Valid (size : WordSize) (p : Placement) : Prop :=
  (∀ x ∈ p.sites.val, x.val % 2 = 0) ∧
  (canonicalWords size p).length * (wordBytes size).val < 2^64

inductive Report where
  | retry (hint : Nat)
  | rejected
  | published
deriving DecidableEq, Repr

private abbrev File := Slice Std.U8

def attempt (size : WordSize) (hint : Std.U64) (file : File) (p : Placement) :
    Result (Report × File × Std.U64) := do
  let enc ← bald_elf_relr.encode p.sites size
  let pass ← layout.actual hint (some ⟨p.bytes, enc.1⟩) (wordBytes size) p.otherFit
  match pass.1 with
  | .Retry => ok (.retry pass.2.val, file, pass.2)
  | .Ready none => ok (.rejected, file, pass.2)
  | .Ready (some table) =>
    let view ← layout.SettledTableVecU64.as_view table
    let data ← layout.SettledTableSharedASliceU64.words view
    let status ← relr_writer.section file (oneSection p.offset p.bytes (wordBytes size)) ⟨some 0#usize⟩ (some data)
    ok (match status.1 with | .Ok () => .published | .Err _ => .rejected, status.2, pass.2)

def predictPass (size : WordSize) (file : List Nat) (p : Placement) : Report × List Nat :=
  let words := canonicalWords size p
  let w := (wordBytes size).val
  let need := words.length * w
  let n := p.bytes.val
  let atByte := p.offset.val
  if need ≤ n ∧ p.otherFit then
    if n % w = 0 ∧ words.length ≤ n / w ∧ atByte + n ≤ file.length then
      (.published, file.take atByte ++
        serialize w false (words ++ List.replicate (n / w - words.length) 1) ++
        file.drop (atByte+n))
    else (.rejected, file)
  else (.retry (max n need), file)

/-- The writer consumes the same slice for an owned or a borrowed reservation. -/
theorem publishWords (size : WordSize) (file : File) (p : Placement) (data : Slice Std.U64)
    (eq : data.val.map UScalar.val = canonicalWords size p)
    (fits : (canonicalWords size p).length * (wordBytes size).val ≤ p.bytes.val ∧ p.otherFit) :
    relr_writer.section file (oneSection p.offset p.bytes (wordBytes size)) ⟨some 0#usize⟩ (some data)
      ⦃ status out =>
        ((match status with | .Ok () => Report.published | .Err _ => .rejected), out.val.map UScalar.val) =
          predictPass size (file.val.map UScalar.val) p ⦄ := by
  let w := UScalar.cast .Usize (wordBytes size)
  have width : w.val = (wordBytes size).val := by
    unfold w
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    cases size <;> simp [wordBytes] <;> scalar_tac
  have pos : w.val ≠ 0 := by rw [width]; cases size <;> decide
  have small : w.val ≤ 8 := by rw [width]; cases size <;> decide
  have get : (oneSection p.offset p.bytes (wordBytes size)).outsecs.index_usize 0#usize =
      ok ⟨p.offset, p.bytes, false⟩ := by simp [oneSection, Slice.index_usize]
  have count : data.len.val = (canonicalWords size p).length := by rw [← eq]; simp
  apply WP.spec_mono (writeFile file _ _ _ get rfl data w rfl pos small)
  rintro ⟨res, out⟩ h
  cases res with
  | Err e =>
    obtain ⟨bad, rfl⟩ := h
    unfold Fits at bad
    rw [count, width, Slice.len_val] at bad
    simp [predictPass, fits, bad]
  | Ok a =>
    cases a
    obtain ⟨good, outEq⟩ := h
    unfold Fits at good
    rw [count, width, Slice.len_val] at good
    rw [width, eq] at outEq
    simp [predictPass, fits, good, outEq, fileBytes, List.map_take, List.map_drop]

theorem passHint (size : WordSize) (hint : Std.U64) (file : File)
    (p : Placement) (valid : Valid size p) :
    attempt size hint file p ⦃ r =>
      (r.1, r.2.1.val.map UScalar.val) = predictPass size (file.val.map UScalar.val) p ∧
      r.2.2.val = max p.bytes.val ((canonicalWords size p).length * (wordBytes size).val) ⦄ := by
  unfold attempt
  apply WP.spec_bind (encodeSites size p.sites valid.1)
  rintro ⟨v, sorted⟩ ⟨_, _, eq⟩
  change v.val.map UScalar.val = canonicalWords size p at eq
  have n : v.val.length = (canonicalWords size p).length := by rw [← eq, List.length_map]
  obtain ⟨h, amount, run⟩ := settleTable hint p.bytes (wordBytes size) v p.otherFit
    (by rw [n]; exact valid.2) (by cases size <;> decide)
  rw [n] at amount run
  simp only [run, bind_ok]
  by_cases fit : (canonicalWords size p).length * (wordBytes size).val ≤ p.bytes.val ∧ p.otherFit
  · rw [ite_eq_left fit]
    simp only [layout.SettledTableVecU64.as_view, layout.SettledTableSharedASliceU64.words, bind_ok]
    apply WP.spec_bind (publishWords size file p v.deref (by simpa [alloc.vec.Vec.deref] using eq) fit)
    rintro ⟨status, out⟩ post
    exact (WP.spec_ok _).mpr ⟨post, amount⟩
  · rw [ite_eq_right fit]
    simp [predictPass, fit, amount]

theorem onePass (size : WordSize) (hint : Std.U64) (file : File)
    (p : Placement) (valid : Valid size p) :
    attempt size hint file p ⦃ r =>
      (r.1, r.2.1.val.map UScalar.val) = predictPass size (file.val.map UScalar.val) p ⦄ := by
  exact WP.spec_mono (passHint size hint file p valid) (fun _ h => h.1)

/-- Run the supplied placements up to the first terminal decision. -/
def publish (size : WordSize) (hint : Std.U64) (file : File) :
    List Placement → Result (List Report × List Nat)
  | [] => ok ([], file.val.map UScalar.val)
  | p :: ps => do
    let r ← attempt size hint file p
    match r.1 with
    | .retry h =>
      let rest ← publish size r.2.2 r.2.1 ps
      ok (.retry h :: rest.1, rest.2)
    | status => ok ([status], r.2.1.val.map UScalar.val)

def forecast (size : WordSize) (file : List Nat) : List Placement → List Report × List Nat
  | [] => ([], file)
  | p :: ps =>
    let r := predictPass size file p
    match r.1 with
    | .retry h =>
      let rest := forecast size r.2 ps
      (.retry h :: rest.1, rest.2)
    | status => ([status], r.2)

theorem publication (size : WordSize) (hint : Std.U64) (file : File)
    (ps : List Placement) (valid : ∀ p ∈ ps, Valid size p) :
    publish size hint file ps ⦃ r => r = forecast size (file.val.map UScalar.val) ps ⦄ := by
  induction ps generalizing hint file with
  | nil => simp [publish, forecast]
  | cons p ps ih =>
    rw [publish, forecast]
    apply WP.spec_bind (onePass size hint file p (valid p (by simp)))
    intro r eq
    rw [← eq]
    cases r.1 with
    | retry h =>
      simp only
      apply WP.spec_bind (ih r.2.2 r.2.1 (fun q hq => valid q (by simp [hq])))
      intro rest he
      simp [he]
    | _ => simp

def paddedWords (size : WordSize) (p : Placement) :=
  canonicalWords size p ++ List.replicate
    (p.bytes.val / (wordBytes size).val - (canonicalWords size p).length) 1

/-- The actual published interval, before the target's byte-order pass. -/
theorem publishedBytes (size : WordSize) (file : File) (p : Placement)
    (out : List Nat) (eq : (Report.published, out) = predictPass size (file.val.map UScalar.val) p) :
    (out.drop p.offset.val).take p.bytes.val =
      serialize (wordBytes size).val false (paddedWords size p) ∧
    (paddedWords size p).length = p.bytes.val / (wordBytes size).val := by
  unfold predictPass at eq
  dsimp only at eq
  split at eq
  · split at eq
    · rename_i room
      obtain ⟨aligned, slots, limit⟩ := room
      have prefixLen : ((file.val.map UScalar.val).take p.offset.val).length = p.offset.val := by
        rw [List.length_take]; omega
      have middle : (serialize (wordBytes size).val false (canonicalWords size p ++
          List.replicate (p.bytes.val / (wordBytes size).val - (canonicalWords size p).length)
            1)).length = p.bytes.val := by
        rw [byteSize, List.length_append, List.length_replicate, Nat.add_sub_of_le slots,
          Nat.mul_comm, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero aligned)]
      rw [(Prod.mk.inj eq).2, List.append_assoc, List.drop_left' prefixLen, List.take_left' middle]
      exact ⟨rfl, by simp only [paddedWords, List.length_append, List.length_replicate,
        Nat.add_sub_of_le slots]⟩
    · cases eq
  · cases eq

theorem readPadding (size : WordSize) (p : Placement) (big : Bool)
    (valid : Valid size p) (fit : ∀ x ∈ p.sites.val, x.val < 256 ^ (wordBytes size).val) :
    readWire (wordBytes size).val big (serialize (wordBytes size).val big (paddedWords size p)) =
      canonical (p.sites.val.map UScalar.val) := by
  apply wireRoundTrip _ (by cases size <;> decide) big _ (canonical_sorted _)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((canonical_mem _ _).mp hx)
    exact valid.1 y hy
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((canonical_mem _ _).mp hx)
    exact fit y hy

/-- Reading just the published section with the mathematical loader recovers
the sorted, distinct sites. For 32-bit output they must fit in 32 bits. -/
theorem readPrediction (size : WordSize) (file : File) (p : Placement)
    (valid : Valid size p) (fit : ∀ x ∈ p.sites.val, x.val < 256 ^ (wordBytes size).val)
    (out : List Nat) (eq : (Report.published, out) = predictPass size (file.val.map UScalar.val) p) :
    readWire (wordBytes size).val false ((out.drop p.offset.val).take p.bytes.val) =
      canonical (p.sites.val.map UScalar.val) := by
  rw [(publishedBytes size file p out eq).1]
  exact readPadding size p false valid fit

theorem readPublished (size : WordSize) (hint : Std.U64) (file : File)
    (p : Placement) (valid : Valid size p)
    (fit : ∀ x ∈ p.sites.val, x.val < 256 ^ (wordBytes size).val) :
    attempt size hint file p ⦃ r => r.1 = .published →
      readWire (wordBytes size).val false
        (((r.2.1.val.map UScalar.val).drop p.offset.val).take p.bytes.val) =
        canonical (p.sites.val.map UScalar.val) ⦄ := by
  apply WP.spec_mono (onePass size hint file p valid)
  intro r eq success
  rw [success] at eq
  exact readPrediction size file p valid fit _ eq

#print axioms passHint
#print axioms onePass
#print axioms publication
#print axioms readPublished
end Relr.Extracted
