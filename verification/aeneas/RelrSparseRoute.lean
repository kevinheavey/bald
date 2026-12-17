import RelrRelaWhole
import RelrSparseCollect

/-! Route plain edits through the reserved file span. Only a retry needs a
load mapping. Carry actual writes through the caller's checkpoint and the
two tag setters, projecting the queue only in the statement of the proof. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Mixed
open decode Edit Reader Replay InPlace Dual.Compact

structure Candidate where
  old : List Rela
  coming : List Rela
  tail : List Rela

def candidate (e : Bound) (new : List Rela) (data : Bytes) (n : Nat) : Candidate :=
  let all := readRows data 0 data.val.length
  let others := (all.drop n).filter fun r => !e.gone r.offset
  ⟨all.take n, new.filter (Residual.first e.kind),
    others ++ new.filter (fun r => !Residual.first e.kind r)⟩

def eligible (src : Source) (b : Snapshot) (e : Bound) (new : List Rela) : Option Candidate := do
  let (_, n) ← allowed b.packed.input b.area src.tagged src.count
  let data ← Reader.window b.packed.input b.area.offset.val b.area.used.val
  some (candidate e new data n)

def schedule (a : Area) (e : Bound) (x : Candidate) :=
  planned a (fun r => e.gone r.offset) x.old x.coming x.tail

def Candidate.Room (x : Candidate) (a : Area) (prior : Queue) : Prop :=
  let bytes := (x.old.length + x.coming.length + x.tail.length) * 24
  bytes ≤ Std.Usize.max ∧ a.offset.val + bytes < 2^64 ∧
    prior.length + x.old.length + x.coming.length + 3 ≤ Std.Usize.max

noncomputable def stageSlice (a : Area) (e : Bound) (new : Slice Rela) (w : Writes)
    (data : Bytes) (n m : Std.Usize) : Result Changes.TrialResult := do
  let hs ← sparse_holes e.gn data n e.g
  let groups ← incoming new e.kind
  let rows ← chunks data (List.range (data.val.length / 24))
  let kept ← sparse_others e.gn data n m e.g
  stageInto w a (rows.take n.val) groups.1.val (kept.val ++ groups.2.val) (hs.val.map UScalar.val)

theorem stageSliceEq (a : Area) (e : Bound) (new : Slice Rela) (w : Writes)
    (data : Bytes) (n m : Std.Usize) (fits : n.val ≤ m.val) (count : m.val = data.val.length / 24)
    (room : (candidate e new.val data n.val).Room a (queue w)) :
    ∃ out, stageSlice a e new w data n m =
        ok ((schedule a e (candidate e new.val data n.val)).1, out) ∧
      queue out = queue w ++ (schedule a e (candidate e new.val data n.val)).2 := by
  obtain ⟨hs, holesRun, hsEq⟩ := returned (holesEq e.gn e.g e.gone e.correct data n (by omega))
  obtain ⟨⟨coming, others⟩, inRun, hc, ho⟩ := returned (incomingEq new e.kind)
  obtain ⟨tail, keepRun, ht⟩ := returned (othersEq e.gn e.g e.gone e.correct data n m fits count)
  let x := candidate e new.val data n.val
  obtain ⟨size, small, space⟩ := room
  rw [queueLength] at space
  obtain ⟨r, u, run, hr, hu⟩ := sparseStageInto w a (fun r => e.gone r.offset) x.old x.coming x.tail
    size small (by unfold x; omega)
  refine ⟨u, ?_, hu⟩
  simp only [stageSlice, holesRun, inRun, keepRun, readChunks, bind_ok, hsEq, hc, ho, ht]
  rw [hr] at run
  exact run

#print axioms stageSliceEq

noncomputable def trySparse (src : Source) (b : Snapshot) (e : Bound) (new : Slice Rela)
    (w : Writes) : Result Changes.TrialResult := do
  let limits ← extent b.packed.input b.area src.tagged src.count
  match limits with
  | none => ok (none, w)
  | some (m, n) =>
    let span ← decode.span b.packed.input b.area.offset b.area.used
    match span with
    | none => ok (none, w)
    | some data => stageSlice b.area e new w data n m

private theorem limitsEq (s : Bytes) (a : Area) (src : Source) (m n : Std.Usize)
    (data : Bytes) (h : some (m.val, n.val) = allowed s a src.tagged src.count)
    (span : Reader.window s a.offset.val a.used.val = some data) :
    n.val ≤ m.val ∧ m.val = data.val.length / 24 := by
  unfold Reader.window at span
  split at span
  · rename_i fit
    cases span
    cases c : src.count with
    | none => simp [allowed, c] at h
    | some k =>
      simp [allowed, c, fit] at h
      simp
      omega
  · contradiction

def staged (src : Source) (b : Snapshot) (e : Bound) (new : List Rela) : Staged :=
  ((eligible src b e new).map (schedule b.area e)).getD (none, [])

theorem trySparseEq (src : Source) (b : Snapshot) (e : Bound) (new : Slice Rela) (w : Writes)
    (room : ∀ x, eligible src b e new.val = some x → x.Room b.area (queue w)) :
    ∃ out, trySparse src b e new w = ok ((staged src b e new.val).1, out) ∧
      queue out = queue w ++ (staged src b e new.val).2 := by
  obtain ⟨limits, run, eq⟩ := returned (sparseAdmission b.packed.input b.area src.tagged src.count)
  simp only [trySparse, run, bind_ok, staged, eligible, ← eq]
  cases limits with
  | none => exact ⟨w, rfl, by simp [projectExtent]⟩
  | some limits =>
    obtain ⟨m, n⟩ := limits
    obtain ⟨span, read, rfl⟩ := returned (spanSpec b.packed.input b.area.offset b.area.used)
    simp only [read, bind_ok]
    cases h : Reader.window b.packed.input b.area.offset.val b.area.used.val with
    | none => exact ⟨w, rfl, by simp [projectExtent]⟩
    | some data =>
      obtain ⟨fits, count⟩ := limitsEq _ _ _ _ _ _ eq h
      exact stageSliceEq b.area e new w data n m fits count (room _ (by
        simp [eligible, ← eq, projectExtent, h]))

#print axioms trySparseEq

def sparsePlan (src : Source) (b : Snapshot) (e : Bound) (new : List Rela) : Residual.Output := do
  let x ← eligible src b e new
  let c ← src.number
  InPlace.predict b.area src.fields.size (c.1.val+8) (fun r => e.gone r.offset) x.old x.coming x.tail

def attempt (img : Image) (b : Snapshot) (e : Bound) (new : List Rela) : Residual.Output :=
  if e.plan.plain then (expected img).bind (fun src => sparsePlan src b e new) else none

def SparseRoom (img : Image) (b : Snapshot) (e : Bound) (new : List Rela) (prior : Queue) : Prop :=
  e.plan.plain → ∀ src, expected img = some src →
    ∀ x, eligible src b e new = some x → x.Room b.area prior

-- On refusal the second component is the restored checkpoint. On success
-- it includes the staged writes and both tag updates.
def routed (prior : Queue) : Residual.Output → Option Area × Queue
  | none => (none, prior)
  | some (a, q) => (some a, prior ++ q)

noncomputable def probe (img : Image) (b : Snapshot) (e : Bound) (new : Slice Rela) (w : Writes) :
    Result Changes.TrialResult := do
  let src ← lookup img
  match src with
  | none => ok (none, w)
  | some tags => trySparse tags b e new w

def finishSparse (img : Image) (trial : Changes.TrialResult) : Result (Option Area × Writes) := do
  match trial.1 with
  | none => ok (none, trial.2)
  | some (a, n) =>
    let (result, w) ← publish_sparse img trial.2 a n
    match result with
    | .Ok _ => ok (some a, w)
    | .Err _ => fail .panic  -- admission already found both fields

noncomputable def dispatch (img : Image) (b : Snapshot) (e : Bound) (new : Slice Rela) (w : Writes) :
    Result (Option Area × Writes) := do
  let trial ← Changes.routeRows e.plan.index.isSome e.plan.template w (fun _ => probe img b e new w)
  finishSparse img trial

private theorem stageBound (a : Area) (e : Bound) (x : Candidate) (q : Queue) (h : x.Room a q) :
    q.length + (schedule a e x).2.length + 2 ≤ Std.Usize.max := by
  have count := sparseCount (fun r => e.gone r.offset) x.old x.coming
  have space := h.2.2
  simp only [schedule, planned, List.length_append, writesAt, List.length_map, put]
  split <;> simp <;> omega

private theorem finishEq (img : Image) (b : Snapshot) (e : Bound) (new : List Rela)
    (src : Source) (found : expected img = some src) (safe : TagRoom img)
    (prior : Queue) (room : ∀ x, eligible src b e new = some x → x.Room b.area prior)
    (w : Writes) (eq : queue w = if (staged src b e new).1.isSome then
      prior ++ (staged src b e new).2 else prior) :
    finishSparse img ((staged src b e new).1, w) ⦃ out =>
      (out.1, queue out.2) = routed prior (sparsePlan src b e new) ⦄ := by
  cases hx : eligible src b e new with
  | none =>
    simp [staged, hx] at eq
    simp [finishSparse, staged, hx, sparsePlan, routed, eq]
  | some x =>
    obtain ⟨c, cnt⟩ : ∃ c, src.number = some c := by
      cases hn : src.number with
      | none => simp [eligible, allowed, Source.count, hn] at hx
      | some c => exact ⟨c, rfl⟩
    have h := room x hx
    have size := h.1
    have small := h.2.1
    have spec := sparseWrites b.area src.fields.size (c.1.val+8)
      (fun r => e.gone r.offset) x.old x.coming x.tail size small
    rw [InPlace.probe, sparseStage _ _ _ _ _ size small, bind_ok, ok.injEq] at spec
    change InPlace.publish _ _ (schedule b.area e x) = _ at spec
    simp only [staged, hx, Option.map_some, Option.getD_some] at eq
    simp only [staged, hx, Option.map_some, Option.getD_some, sparsePlan, Option.bind_eq_bind,
      Option.bind_some, cnt, ← spec, InPlace.publish]
    cases hs : (schedule b.area e x).1 with
    | none =>
      simp [hs] at eq
      simp [finishSparse, routed, eq]
    | some result =>
      obtain ⟨a, n⟩ := result
      simp [hs] at eq
      have space := stageBound b.area e x prior h
      have len := congrArg List.length eq
      simp at len
      obtain ⟨out, run, q⟩ := sparseTags img w a n src found c cnt safe (by omega)
      simp [finishSparse, run, routed, q, eq, InPlace.tags]

theorem routeEq (img : Image) (b : Snapshot) (e : Bound) (new : Slice Rela) (w : Writes)
    (safe : TagRoom img) (room : SparseRoom img b e new.val (queue w)) :
    dispatch img b e new w ⦃ out => (out.1, queue out.2) = routed (queue w) (attempt img b e new.val) ⦄ := by
  unfold dispatch attempt
  by_cases gate : e.plan.plain = true
  · have plain : e.plan.index.isSome = false ∧ e.plan.template = false := by
      simpa [Changes.Plan.plain] using gate
    rw [plain.1, plain.2, ite_eq_left gate]
    cases found : expected img with
    | none =>
      have empty : probe img b e new w = ok (none, w) := by simp [probe, lookupEq, found]
      obtain ⟨u, run, eq⟩ := Changes.checkpoint w (fun _ => probe img b e new w)
        none w [] empty (by simp)
      simp [run, finishSparse, routed, eq]
    | some src =>
      obtain ⟨u, run, eq⟩ := trySparseEq src b e new w (room gate src found)
      have trial : probe img b e new w = ok ((staged src b e new.val).1, u) := by
        simp [probe, lookupEq, found, run]
      obtain ⟨v, route, hv⟩ := Changes.checkpoint w (fun _ => probe img b e new w)
        _ u _ trial eq
      rw [route, bind_ok]
      exact finishEq img b e new.val src found safe _ (room gate src found) v hv
  · have skip : e.plan.index.isSome || e.plan.template := by
      cases hi : e.plan.index <;> simp [Changes.Plan.plain, hi] at gate ⊢
      exact gate
    rw [Changes.bypass _ _ _ _ skip, bind_ok, ite_eq_right gate]
    simp [finishSparse, routed]

#print axioms routeEq
end Relr.Extracted.Mixed
