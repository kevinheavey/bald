import RelrSparseFill

/-! The extracted fill_relatives loops produce the ordered transfer log.
Aeneas also supplies the addresses, encoder and capacity decision. A late refusal
keeps the tentative writes visible until the caller rolls them back. -/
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

noncomputable def collect (old coming : List Rela) (hs : List Nat) : Result (Option (Std.Usize × Log)) :=
  if bounds : old.length ≤ Std.Usize.max ∧ hs.length ≤ Std.Usize.max ∧ coming.length ≤ Std.Usize.max then
    sparse_fill (Slice.from old bounds.1) (alloc.vec.Vec.from (hs.map idx) (by simpa using bounds.2.1))
      (alloc.vec.Vec.from coming bounds.2.2)
  else fail .panic

theorem collected (gone : Rela → Bool) (old coming : List Rela)
    (room : old.length + coming.length ≤ Std.Usize.max) :
    ∃ n log, collect old coming (holes gone 0 old) = ok (some (n, log)) ∧
      n.val = split gone old coming ∧ seen log = sparse gone old coming := by
  have h : (holes gone 0 old).length ≤ old.length := Nat.le.intro (holes_length gone old 0)
  have same : ((holes gone 0 old).map idx).map UScalar.val = holes gone 0 old := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro i hi
    exact idxVal i (by have := (Sparse.bounds gone hi).2; omega)
  unfold collect
  rw [dite_eq_left (by omega)]
  obtain ⟨n, log, run, count, order⟩ :=
    sparseTransfers gone (Slice.from old (by omega))
      (alloc.vec.Vec.from ((holes gone 0 old).map idx) (by rw [List.length_map]; omega))
      (alloc.vec.Vec.from coming (by omega)) (by simpa using same) (by simpa using room)
  exact ⟨n, log, run, by simpa using count, by simpa using order⟩

abbrev Staged := Option (Area × Std.U64) × Queue

noncomputable def stage (a : Area) (gone : Rela → Bool) (old coming tail : List Rela) :
    Result Staged := do
  let hs := (List.range' 0 old.length).filter fun j => old[j]?.elim true gone
  let out ← collect old coming hs
  match out with
  | none => ok (none, [])
  | some (n, changes) =>
    let q ← slots a (seen changes)
    let size ← sparse_size n (idx tail.length)
    let bytes ← Residual.encodeAll tail
    let p ← sparse_tail a n
    let tentative := q ++ put p.val bytes
    let out ← a.with_used size
    ok (out.map (·, scalar n.val), tentative)

def planned (a : Area) (gone : Rela → Bool) (old coming tail : List Rela) : Staged :=
  let n := split gone old coming
  let size := (n + tail.length) * 24
  let writes := writesAt a (sparse gone old coming) ++ put (a.offset.val + n * 24) (tail.flatMap wire)
  (if size ≤ a.capacity.val then some (resized a size, scalar n) else none, writes)

def publish (z c : Nat) (st : Staged) : Residual.Output :=
  st.1.map fun (next, n) => (next, st.2 ++ tags z c next.used.val n.val)

noncomputable def probe (a : Area) (z c : Nat) (gone : Rela → Bool) (old coming tail : List Rela) :
    Result Residual.Output := do
  let st ← stage a gone old coming tail
  ok (publish z c st)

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

theorem sparseStage (a : Area) (gone : Rela → Bool) (old coming tail : List Rela)
    (room : (old.length + coming.length + tail.length) * 24 ≤ Std.Usize.max)
    (small : a.offset.val + (old.length + coming.length + tail.length) * 24 < 2^64) :
    stage a gone old coming tail = ok (planned a gone old coming tail) := by
  let hs := holes gone 0 old
  let n := split gone old coming
  have h : hs.length ≤ old.length := Nat.le.intro (holes_length gone old 0)
  have eq : n = old.length - hs.length + coming.length := (hole_balance gone old coming).1
  have ht := idxVal tail.length (by omega)
  obtain ⟨m, log, run, hm, hl⟩ := collected gone old coming (by omega)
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
  unfold n at addr raw
  simp only [stage, Sparse.indices, run, bind_ok, hl, hm, addr, sz,
    Residual.encoded, off, pos, Area.with_used, core.bool.Bool.then_some, planned]
  by_cases fit : (n + tail.length) * 24 ≤ a.capacity.val <;> unfold n at fit <;> simp [hsiz, fit]
  rw [raw]
  rfl

#print axioms sparseStage

theorem sparseWrites (a : Area) (z c : Nat) (gone : Rela → Bool) (old coming tail : List Rela)
    (room : (old.length + coming.length + tail.length) * 24 ≤ Std.Usize.max)
    (small : a.offset.val + (old.length + coming.length + tail.length) * 24 < 2^64) :
    probe a z c gone old coming tail = ok (InPlace.predict a z c gone old coming tail) := by
  rw [probe, sparseStage a gone old coming tail room small, bind_ok]
  unfold planned InPlace.publish InPlace.predict
  dsimp only
  split
  · have count := (hole_balance gone old coming).1
    have size : (split gone old coming + tail.length) * 24 < 2^64 := by omega
    have n : split gone old coming < 2^64 := by omega
    have val (x : Nat) (hx : x < 2^64) : (scalar (ty := .U64) x).val = x := by
      change (BitVec.ofNat 64 x).toNat = x
      exact Nat.mod_eq_of_lt hx
    change ok (some (_, _ ++ tags z c (scalar (ty := .U64) _).val (scalar (ty := .U64) _).val)) = _
    rw [val _ size, val _ n]
  · rfl

#print axioms sparseWrites
end Relr.Extracted
