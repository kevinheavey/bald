import RelrSparseBounds
import RelrSparsePlan

/-! The iterator schedule is modeled by Sparse.transfer. Aeneas supplies
the row counts, addresses, encoder and capacity decision. A rejected probe
returns no queue, so the caller falls back at the pre-probe checkpoint. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode Reader Edit Dual.Compact
namespace InPlace

def slots (a : Area) : List (Nat × Rela) → Result Queue
  | [] => ok []
  | (i, r) :: rest => do
    let p ← sparse_slot a (idx i)
    let bytes ← r.encode
    let more ← slots a rest
    ok ((p.val, bytes.val.map UScalar.val) :: more)

def writesAt (a : Area) (xs : List (Nat × Rela)) : Queue :=
  xs.map fun (i, r) => (a.offset.val + i * 24, wire r)

private theorem slotsEq (a : Area) (xs : List (Nat × Rela)) (n : Nat)
    (room : n * 24 ≤ Std.Usize.max) (small : a.offset.val + n * 24 < 2^64)
    (valid : ∀ p ∈ xs, p.1 < n) : slots a xs = ok (writesAt a xs) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i, r⟩ := p
    have lt : i < n := valid _ List.mem_cons_self
    have eq := idxVal i (by omega)
    obtain ⟨_, addr, pos⟩ := returned (sparseSlot a (idx i) (by omega) (by omega))
    obtain ⟨_, enc, bs⟩ := returned (encodeRow r)
    have recEq := ih (fun p h => valid p (List.mem_cons_of_mem _ h))
    simp [slots, addr, pos, enc, bs, eq, recEq, writesAt]

def tags (sizePos countPos size n : Nat) : Queue :=
  [(sizePos, octets 8 size), (countPos, octets 8 n)]

def probe (a : Area) (z c : Nat) (gone : Rela → Bool) (old coming tail : List Rela) :
    Result Residual.Output := do
  let hs := (List.range' 0 old.length).filter fun j => old[j]?.elim true gone
  let pair ← sparse_shape (idx old.length) (idx hs.length) (idx coming.length)
  let n := pair.1
  match Sparse.transfer old coming hs n.val pair.2.val with
  | none => ok none
  | some changes =>
    let q ← slots a changes
    let size ← sparse_size n (idx tail.length)
    let bytes ← Residual.encodeAll tail
    let p ← sparse_tail a n
    let tentative := q ++ put p.val bytes
    let out ← a.with_used size
    match out with
    | none => ok none
    | some next => ok (some (next, tentative ++ tags z c size.val n.val))

def predict (a : Area) (z c : Nat) (gone : Rela → Bool) (old coming tail : List Rela) :
    Residual.Output :=
  let n := split gone old coming
  let size := (n + tail.length) * 24
  if size ≤ a.capacity.val then
    some (resized a size, writesAt a (sparse gone old coming) ++
      put (a.offset.val + n * 24) (tail.flatMap wire) ++ tags z c size n)
  else none

end InPlace
open InPlace

theorem sparseWrites (a : Area) (z c : Nat) (gone : Rela → Bool) (old coming tail : List Rela)
    (room : (old.length + coming.length + tail.length) * 24 ≤ Std.Usize.max)
    (small : a.offset.val + (old.length + coming.length + tail.length) * 24 < 2^64) :
    probe a z c gone old coming tail = ok (InPlace.predict a z c gone old coming tail) := by
  let hs := holes gone 0 old
  let n := split gone old coming
  have h : hs.length ≤ old.length := Nat.le.intro (holes_length gone old 0)
  have eq : n = old.length - hs.length + coming.length := (hole_balance gone old coming).1
  have ho := idxVal old.length (by omega)
  have hh := idxVal hs.length (by omega)
  have hc := idxVal coming.length (by omega)
  have ht := idxVal tail.length (by omega)
  obtain ⟨⟨m, f⟩, shape, hm, hf⟩ := returned
    (sparseShape (idx old.length) (idx hs.length) (idx coming.length) (by omega) (by omega))
  simp only [ho, hh, hc, ← eq] at hm hf
  obtain ⟨size, sz, hsiz⟩ := returned (sparseSize m (idx tail.length) (by omega) (by omega))
  rw [hm, ht] at hsiz
  obtain ⟨_, off, pos⟩ := returned (sparseTail a m (by omega) (by omega))
  have addr := slotsEq a (sparse gone old coming) n (by omega) (by omega) (by
    intro p hp
    rw [(sparse_exact gone old coming).1] at hp
    obtain ⟨j, r⟩ := p
    have mem := (List.of_mem_zip hp).1
    change j < n
    rcases List.mem_append.mp mem with x | x
    · have hi := (Sparse.bounds gone x).2
      rw [front, List.length_take, Nat.zero_add] at hi
      exact Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
    · rw [List.mem_range'_1] at x
      change old.length ≤ j ∧ j < old.length + (n - old.length) at x
      omega)
  have raw : size = scalar (ty := .U64) ((n + tail.length) * 24) := by
    rw [← hsiz]
    simp [scalar]
  unfold hs at shape hf
  unfold n at hm hsiz addr raw
  simp only [probe, Sparse.indices, shape, bind_ok, hm, hf, Sparse.transfer_exact, addr, sz,
    Residual.encoded, off, pos, Area.with_used, core.bool.Bool.then_some, InPlace.predict]
  by_cases fit : (n + tail.length) * 24 ≤ a.capacity.val <;> unfold n at fit <;> simp [hsiz, fit]
  rw [raw]
  rfl

#print axioms sparseWrites
end Relr.Extracted
