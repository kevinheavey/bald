import DriverMapReturnTrace
import DriverFreshZeros

/-! Fresh, unsplit Linux output on the normal path of DriverMapReturnTrace.
The OS argument is the result of the actual map_mut call. None denotes a
mapping error and some b the complete writable slice. The slice stays
exclusively owned with stable length and contents. No assumption about
its size relative to the request is needed for classification. -/
namespace DriverMapReturn
open DriverMapExtract DriverFreshZeros LinkRoutes

def Small (r : Request) : Prop :=
  Ordinary r ∧ r.prepared = none ∧ r.total < 65536

def interpret (n : Nat) (os : Option ByteArray) : Trace → Option Outcome
  | .os yes no => if os.isSome then interpret n os yes else interpret n os no
  | .short yes no => do
      let b ← os
      if b.size < n then interpret n os yes else interpret n os no
  | .ret x => some x

/-- Compose the decision, live locals at the fresh continuation, extracted
policy test, and the continuation through the Result return. The field
populate_min_bytes of output::PRODUCTION is 64 << 10. -/
def project (r : Request) (os : Option ByteArray) : Option Outcome := do
  match ← run r with
  | .reject => return .invalid
  | .fresh =>
    let pc ← resume 48 0 input
    let .ge ← populateComparison | none
    let trace ← follow (decide (r.total ≥ 65536)) 80 pc locals
    interpret r.total os trace
  | _ => none

theorem classify (r : Request) (h : Small r) (os : Option ByteArray) :
    project r os = some (if r.total < r.sym then .invalid else
      match os with
      | none => .osError
      | some b => if b.size < r.total then .tooShort else .ok false false) := by
  obtain ⟨ordinary, fresh, small⟩ := h
  unfold project
  by_cases bad : r.total < r.sym
  · rw [(bounds r ordinary).2.2.1.mpr bad, ite_eq_left bad]
    rfl
  · obtain ⟨leaf, pc⟩ := reached r ordinary fresh (by omega)
    have cutoff : ¬ r.total ≥ 65536 := by omega
    rw [leaf, ite_eq_right bad]
    cases os <;> simp [pc, production, cutoff, returned, interpret]
    split <;> rfl

/-- Coverage is necessary as well as sufficient. In particular a short
successful OS mapping cannot become a returned PopulatingMap. -/
theorem success (r : Request) (h : Small r) (b : ByteArray) :
    project r (some b) = some (.ok false false) ↔
      r.sym ≤ r.total ∧ r.total ≤ b.size := by
  rw [classify r h]
  change some (if r.total < r.sym then Outcome.invalid else
    if b.size < r.total then .tooShort else .ok false false) = _ ↔ _
  split
  · simp_all; omega
  · split <;> simp_all

/-- A no-worker result has no helper writes. There was no tail overlay,
advice loop or reused clearing on the checked path. -/
def touches : Outcome → Option (List Nat)
  | .ok false _ => some []
  | _ => none

def visible (r : Request) (b : ByteArray) : Option ByteArray := do
  let .ok _ _ ← project r (some b) | none
  guard writerView
  return b.extract 0 r.total

/-- Contract at map_mut only. The file began empty, was extended to
capacity, and the offset-zero mapping reads that file byte for byte.
A normal file-backed slice is representable by isize. -/
structure FreshFile (capacity : Nat) (b : ByteArray) : Prop where
  addressable : capacity < 2^63
  size : b.size = capacity
  read : ∀ i < capacity, b.data[i]? = (resize ByteArray.empty capacity).data[i]?

theorem sameBytes {capacity : Nat} {b : ByteArray} (file : FreshFile capacity b) :
    b = resize ByteArray.empty capacity := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  by_cases inside : i < capacity
  · exact file.read i inside
  · have len : b.data.size = capacity := file.size
    simp [len, resize, Nat.le_of_not_gt inside]

/-- The successful normal return supplies the same bytes, size and
touch list to the fresh-zero replay. Include the half-open symbol tail
and all of its subranges, even the empty range at EOF. -/
theorem mappedReturn (r : Request) (h : Small r) {capacity : Nat} {b : ByteArray}
    (file : FreshFile capacity b) (fits : r.sym ≤ r.total) (sized : r.total ≤ capacity) :
    project r (some b) = some (.ok false false) ∧
    (project r (some b) >>= touches) = some [] ∧
    visible r b = mapped capacity r.total [] ∧
    visible r b = some (zeros r.total) ∧
    (∀ off len, off + len ≤ r.total - r.sym →
      r.sym + off + len ≤ capacity ∧
      (b.extract 0 r.total).extract (r.sym + off) (r.sym + off + len) = zeros len) := by
  have ok := (success r h b).mpr ⟨fits, by rw [file.size]; exact sized⟩
  have view : visible r b = some (b.extract 0 r.total) := by
    unfold visible
    rw [ok, prefixView]
    rfl
  have same : visible r b = mapped capacity r.total [] := by
    rw [view, sameBytes file, mapped, ite_eq_left ⟨sized, rfl⟩]
    rfl
  have zero := same.trans (mapped_eq sized (by simp))
  refine ⟨ok, by rw [ok]; rfl, same, zero, ?_⟩
  intro off len span
  refine ⟨by omega, ?_⟩
  rw [Option.some.inj (view.symm.trans zero)]
  exact gap (jobs := []) (by omega) (by simp [Gap])

/-- No coverage premise. A short file reaches Err, and otherwise
the actual worker field determines the list used by mapped. -/
theorem handoff (r : Request) (h : Small r) {capacity : Nat} {b : ByteArray}
    (file : FreshFile capacity b) (fits : r.sym ≤ r.total) :
    if capacity < r.total then
      project r (some b) = some .tooShort ∧ visible r b = none
    else
      ∃ ts, project r (some b) = some (.ok false false) ∧
        (project r (some b) >>= touches) = some ts ∧
        (∀ i ∈ ts, i < r.total ∧ i < capacity) ∧
        visible r b = mapped capacity r.total ts ∧
        mapped capacity r.total ts = some (zeros r.total) := by
  split
  · have short : project r (some b) = some .tooShort := by
      rw [classify r h, ite_eq_right (by omega)]
      change some (if b.size < r.total then Outcome.tooShort else .ok false false) = _
      rw [file.size, ite_eq_left (by omega)]
    exact ⟨short, by unfold visible; rw [short]; rfl⟩
  · obtain ⟨ok, ts, same, zero, _⟩ := mappedReturn r h file fits (by omega)
    exact ⟨[], ok, ts, by simp, same, same.symm.trans zero⟩

#print axioms handoff
#print axioms classify
#print axioms success
#print axioms sameBytes
#print axioms mappedReturn
end DriverMapReturn
