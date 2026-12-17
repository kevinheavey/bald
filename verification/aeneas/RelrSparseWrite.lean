import RelrSparseFill

/-! The extracted fill_relatives loops produce the ordered transfer log.
Aeneas also supplies the addresses, encoder and capacity decision. A late refusal
keeps the tentative writes visible until the caller rolls them back. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode Reader Edit Dual.Compact
namespace InPlace

def slots (a : Area) (w : Writes) : List (Nat × Rela) → Result Writes
  | [] => ok w
  | (i, r) :: rest => do
    let next ← put_sparse w a (idx i) r
    slots a next rest

def writesAt (a : Area) (xs : List (Nat × Rela)) : Queue :=
  xs.map fun (i, r) => (a.offset.val + i * 24, wire r)

private theorem slotEq (a : Area) (w : Writes) (i : Std.Usize) (r : Rela)
    (room : i.val * 24 ≤ Std.Usize.max) (small : a.offset.val + i.val * 24 < 2^64)
    (space : w.bytes.val.length < Std.Usize.max) :
    put_sparse w a i r ⦃ out => queue out = queue w ++ [(a.offset.val + i.val * 24, wire r)] ⦄ := by
  have eq : put_sparse w a i r = (do
      let p ← sparse_slot a i
      let raw ← r.encode
      let data ← alloc.slice.Slice.to_vec core.clone.CloneU8 raw.to_slice
      w.put p data) := by
    simp [put_sparse, sparse_slot, lift]
  rw [eq]
  apply WP.spec_bind (sparseSlot _ _ room small)
  intro p hp
  apply WP.spec_bind (encodeRow r)
  intro raw h
  apply WP.spec_bind (alloc.slice.Slice.to_vec_spec _ _ (by intros; rfl))
  intro v hv
  have bs : v.val = raw.val := by simpa [Array.to_slice, alloc.vec.Vec.val] using congrArg Slice.val hv.symm
  apply WP.spec_mono (enqueue _ _ _ space)
  intro out hq
  have nonempty : wire r ≠ [] := by simp [wire, octets]
  simp [hq, Edit.bytes, bs, h, put, hp, nonempty]

private theorem tailEq (a : Area) (w : Writes) (i : Std.Usize) (v : alloc.vec.Vec Std.U8)
    (room : i.val * 24 ≤ Std.Usize.max) (small : a.offset.val + i.val * 24 < 2^64)
    (space : w.bytes.val.length < Std.Usize.max) :
    put_tail w a i v ⦃ out => queue out = queue w ++ put (a.offset.val + i.val * 24) (Edit.bytes v) ⦄ := by
  have eq : put_tail w a i v = (do let p ← sparse_tail a i; w.put p v) := by
    simp [put_tail, sparse_tail, lift]
  rw [eq]
  apply WP.spec_bind (sparseTail _ _ room small)
  intro p hp
  apply WP.spec_mono (enqueue _ _ _ space)
  intro out hq
  rw [hq, hp]

private theorem slotsEq (a : Area) (w : Writes) (xs : List (Nat × Rela)) (n : Nat)
    (room : n * 24 ≤ Std.Usize.max) (small : a.offset.val + n * 24 < 2^64)
    (valid : ∀ p ∈ xs, p.1 < n) (space : w.bytes.val.length + xs.length ≤ Std.Usize.max) :
    slots a w xs ⦃ out => queue out = queue w ++ writesAt a xs ⦄ := by
  induction xs generalizing w with
  | nil => simp [slots, writesAt]
  | cons p xs ih =>
    obtain ⟨i, r⟩ := p
    have lt : i < n := valid _ List.mem_cons_self
    have eq := idxVal i (by omega)
    rw [List.length_cons] at space
    rw [slots]
    apply WP.spec_bind (slotEq _ _ _ _ (by omega) (by omega) (by omega))
    intro u h
    have len := congrArg List.length h
    simp at len
    simpa [writesAt, h, eq] using ih u (fun p hp => valid p (List.mem_cons_of_mem _ hp)) (by omega)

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

noncomputable def stageInto (w : Writes) (a : Area) (old coming tail : List Rela) (hs : List Nat) :
    Result (Option (Area × Std.U64) × Writes) := do
  let out ← collect old coming hs
  match out with
  | none => ok (none, w)
  | some (n, changes) =>
    let q ← slots a w (seen changes)
    let size ← sparse_size n (idx tail.length)
    if fit : tail.length ≤ Std.Usize.max then
      let bytes ← serialize_rows (Slice.from tail fit)
      let tentative ← put_tail q a n bytes
      let area ← a.with_used size
      ok (area.map (·, scalar n.val), tentative)
    else fail .panic

def empty : Writes := ⟨alloc.vec.Vec.new _⟩

noncomputable def stage (a : Area) (gone : Rela → Bool) (old coming tail : List Rela) :
    Result Staged := do
  let hs := (List.range' 0 old.length).filter fun j => old[j]?.elim true gone
  let st ← stageInto empty a old coming tail hs
  ok (st.1, queue st.2)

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

theorem sparseCount (gone : Rela → Bool) (old coming : List Rela) :
    (sparse gone old coming).length ≤ old.length + coming.length := by
  rw [(sparse_exact gone old coming).1, List.length_zip, List.length_append, List.length_range']
  have balance := (hole_balance gone old coming).1
  have count : (holes gone 0 (front gone old coming)).length ≤ (front gone old coming).length :=
    Nat.le.intro (holes_length gone _ 0)
  rw [front, List.length_take] at count
  unfold front
  omega

theorem sparseStageInto (w : Writes) (a : Area) (gone : Rela → Bool) (old coming tail : List Rela)
    (room : (old.length + coming.length + tail.length) * 24 ≤ Std.Usize.max)
    (small : a.offset.val + (old.length + coming.length + tail.length) * 24 < 2^64)
    (space : w.bytes.val.length + old.length + coming.length + 1 ≤ Std.Usize.max) :
    ∃ r out, stageInto w a old coming tail (holes gone 0 old) = ok (r, out) ∧
      r = (planned a gone old coming tail).1 ∧ queue out = queue w ++ (planned a gone old coming tail).2 := by
  let hs := holes gone 0 old
  let n := split gone old coming
  have h : hs.length ≤ old.length := Nat.le.intro (holes_length gone old 0)
  have eq : n = old.length - hs.length + coming.length := (hole_balance gone old coming).1
  have ht := idxVal tail.length (by omega)
  obtain ⟨m, log, run, hm, hl⟩ := collected gone old coming (by omega)
  obtain ⟨size, sz, hsiz⟩ := returned (sparseSize m (idx tail.length) (by omega) (by omega))
  rw [hm, ht] at hsiz
  have count := sparseCount gone old coming
  obtain ⟨u, addr, hu⟩ := returned (slotsEq a w (sparse gone old coming) n (by omega) (by omega) (by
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
      omega) (by omega))
  have len := congrArg List.length hu
  simp [writesAt] at len
  have fit : tail.length ≤ Std.Usize.max := by omega
  obtain ⟨bs, ser, raw⟩ := returned (Residual.serializeEq (Slice.from tail fit) (by simp; omega))
  obtain ⟨v, putRun, hv⟩ := returned (tailEq a u m bs (by omega) (by omega) (by omega))
  have used : size = scalar (ty := .U64) ((n + tail.length) * 24) := by
    rw [← hsiz]
    exact (asScalar _).symm
  refine ⟨_, v, ?_, rfl, ?_⟩
  · simp only [stageInto, run, bind_ok, hl, addr, sz, dite_eq_left fit, ser, putRun,
      Area.with_used, core.bool.Bool.then_some, planned]
    by_cases fits : (n + tail.length) * 24 ≤ a.capacity.val <;> unfold n at fits <;>
      simp [hm, hsiz, fits]
    rw [used]
    rfl
  · simp [hv, hu, raw, planned, hm]

#print axioms sparseStageInto

theorem sparseStage (a : Area) (gone : Rela → Bool) (old coming tail : List Rela)
    (room : (old.length + coming.length + tail.length) * 24 ≤ Std.Usize.max)
    (small : a.offset.val + (old.length + coming.length + tail.length) * 24 < 2^64) :
    stage a gone old coming tail = ok (planned a gone old coming tail) := by
  have bound : 1 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨r, u, run, hr, hu⟩ := sparseStageInto InPlace.empty a gone old coming tail room small
    (by change 0 + _ + _ + 1 ≤ _; omega)
  simp only [stage, Sparse.indices, run, bind_ok, hr, hu, show queue InPlace.empty = [] from rfl,
    List.nil_append]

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
