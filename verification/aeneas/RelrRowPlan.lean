import RelrPatchCapacity

/-! Relate the speculative row fold to the editor's all-or-nothing result.
The loader sees one visit per distinct site. The incremental reader can
still reject that same table on the next edit. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Edit
open decode History Reader Replay

theorem destinations (loc : Locate) (k : Std.U32) (rs : List Rela)
    (mapped : allMapped loc k rs) :
    targets (rs.map (record k)) = (placed loc k rs).map UScalar.val := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases pack : packs k r
    · simp only [allMapped, List.filter_cons, decide_eq_true pack, ite_true, List.all_cons,
        Bool.and_eq_true] at mapped
      have rest := ih mapped.2
      simpa [targets, eligibleRecord, pack, placed, mapped.1,
        show (record k r).site = r.offset.val from rfl] using
        congrArg (List.cons r.offset.val) rest
    · simp only [allMapped, List.filter_cons, decide_eq_false pack, Bool.false_eq_true, ite_false] at mapped
      simpa [targets, eligibleRecord, pack, placed] using ih mapped

/-- The predicted queue includes *all* addends in encounter order. A
failed mapping or a failed capacity check restores exactly the old queue. -/
theorem planned (t : Tags) (a : Area) (loc : Locate) (k : Std.U32) (prior : Queue)
    (rs : List Rela) (old : List Std.U64) :
    historyResult t a loc k prior rs old [] prior =
      let bs := data (old ++ placed loc k rs)
      let area := resized a bs.length
      if allMapped loc k rs then
        if bs.length ≤ a.capacity.val then
          (.Ok (rs.filter fun r => !decide (packs k r), area),
            prior ++ adds loc k rs ++ publication t area bs)
        else (.Err full, prior)
      else (.Err missing, prior) := by
  unfold historyResult
  dsimp only
  cases h : allMapped loc k rs with
  | false =>
    unfold allMapped at h
    simp only [h, Bool.false_eq_true, ite_false]
  | true =>
    have eq := destinations loc k rs h
    unfold allMapped at h
    simp [h, eq, data, History.publish, wireCodec, emit, adds]

theorem member (loc : Locate) (k : Std.U32) (rs : List Rela) (q : Nat) :
    q ∈ (placed loc k rs).map UScalar.val ↔ ∃ r ∈ rs, hits loc k q r := by
  simp [placed, List.mem_map, hits, and_left_comm, and_comm]

theorem foldBound (loc : Locate) (k : Std.U32) (rs : List Rela) (q x : Nat)
    (hx : x < modulus 8) : rs.foldl (update loc k q) x < modulus 8 := by
  induction rs generalizing x with
  | nil => exact hx
  | cons r rs ih =>
    apply ih
    unfold update
    split
    · exact r.addend.bv.isLt
    · exact hx

def kept (e : Request) (xs : List Nat) :=
  (xs.map (scalar (ty := .U64))).filter fun x => !e.gone x

private theorem evenOld (img : decode.Image) (tags : Tags) (xs : List Nat)
    (read : expectedTable img = .found tags xs) : EvenSites xs := by
  unfold expectedTable at read
  split at read <;> try contradiction
  split at read <;> try contradiction
  rename_i _ eq
  cases read
  obtain ⟨s, _, parsed⟩ := Option.bind_eq_some_iff.mp eq
  rw [incrementalSpec] at parsed
  split at parsed <;> try contradiction
  cases parsed
  exact evenWords _ 0 rfl

theorem readPlan (img : decode.Image) (tags : Tags) (xs : List Nat)
    (read : expectedTable img = .found tags xs) (e : Request) (loc : Locate) :
    let sites := kept e xs ++ placed loc e.kind e.rows.val
    readWire 8 false (data sites) = canonical (sites.map UScalar.val) := by
  let sites := kept e xs ++ placed loc e.kind e.rows.val
  let ys := sites.map UScalar.val
  have even : ∀ x ∈ canonical ys, x % 2 = 0 := by
    intro x hx
    have h := (canonical_mem x ys).mp hx
    unfold ys sites at h
    rw [List.map_append] at h
    rcases List.mem_append.mp h with old | added
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp old
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
      have even := evenOld _ _ _ read z hz
      change z % 2^64 % 2 = 0
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), even]
    · obtain ⟨r, _, hit⟩ := (member ..).mp added
      simp [hits] at hit
      rw [← hit.2.2]
      exact hit.1.2.2
  have fit : ∀ x ∈ canonical ys, x < 256 ^ 8 := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ((canonical_mem x ys).mp hx)
    exact y.bv.isLt
  simpa [emit, data, ys, sites] using
    wireRoundTrip 8 (.inr rfl) false _ (canonical_sorted ys) even fit 0

/-- Loader membership comes from decoding the actual serialized plan.
Do not require that the checked incremental reader can reopen it. -/
theorem visits (img : decode.Image) (tags : Tags) (xs : List Nat)
    (read : expectedTable img = .found tags xs) (e : Request)
    (loc : Locate) (q bias : Nat) (m : Memory) :
    let sites := kept e xs ++ placed loc e.kind e.rows.val
    let decoded := readWire 8 false (data sites)
    decoded.count q = (if q ∈ sites.map UScalar.val then 1 else 0) ∧
    decoded.foldl (relocate 8 bias) m q =
      (if q ∈ sites.map UScalar.val then (m q + bias) % modulus 8 else m q) := by
  dsimp only
  rw [readPlan _ _ _ read]
  simpa only [canonical_mem] using ordered_load 8 bias q _
    (canonical_sorted ((kept e xs ++ placed loc e.kind e.rows.val).map UScalar.val)) m

#print axioms planned
#print axioms visits
end Relr.Extracted.Edit
