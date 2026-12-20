import RelrDualStrategy
import RelrSparse
import RelrOrderMirHistory

/-!
Use the translated RELR rewrite and both RELA writers in a history
alternating between full and sparse RELA publication. When sparse
reuse is possible, replace just the rebuild suffix of the queue.
-/
namespace Relr.Dual.Rust

open Store FileHistory Rebuild InPlace

variable {p : Plan} {d : Layouts} {e : Edit} {f : File} {idx : Option Nat}

/-- The transaction's RELR queue is preserved verbatim. The tail length
counts nonempty writes, so a zero-byte RELA payload consumes no slot. -/
def select (d : Layouts) (e : Edit) (f : File) (s : Snapshot) (flag : Bool)
    (report : Report) (full : List Write) :=
  match Strategy.use d e f s.rows flag report with
  | none => full
  | some o =>
    let tail := rebuild s.right e (e.next s.rows) (some o)
    match Sparse.plan d e o s.rows with
    | some ws => full.take (full.length - tail.length) ++ ws
    | none => full

private theorem keep_left (left right : List Write) :
    (left ++ right).take ((left ++ right).length - right.length) = left := by
  rw [List.length_append, Nat.add_sub_cancel, List.take_left]

theorem select_exact (r : Ready d p f) (cnt : Counter d f idx p.rela)
    (e : Edit) (flag : Bool) :
    let s := Snapshot.mk d.left d.right (Decisions.render 8 false p.relr) p.rela
    let report := (predict d p e).2
    let full := records d idx p e
    select d e f s flag report full = Strategy.choose d e f p.rela flag report full := by
  dsimp only [select, Strategy.choose]
  cases h : Strategy.use d e f p.rela flag (predict d p e).2 with
  | none => rfl
  | some o =>
    have enabled : (assess d e (candidate d p e)).ok ∧ idx = some o := by
      unfold Strategy.use at h
      split at h
      · rename_i guard
        simp only [Bool.and_eq_true] at guard
        exact ⟨guard.1.1.1.2, cnt.1.symm.trans h⟩
      · cases h
    have capacity : 24 * (e.next p.rela).length ≤ e.capacity := by
      have pass := enabled.1
      unfold assess at pass
      cases code : (candidate d p e).2 <;>
        simp only [code, verdict] at pass <;> try cases pass
      split at pass
      · rename_i ok
        simp only [screen, Bool.and_eq_true, decide_eq_true_eq] at ok
        exact ok.1.1.1.2
      · cases pass
    dsimp only
    rw [Sparse.plan_exact d e o _ capacity, enabled.2, records, ite_eq_left enabled.1]
    have issued_eq : issued 8 false d.left (disk f) e.request =
        putAll (batch 8 false d.left e.request
          (Decisions.render 8 false (candidate d p e).1.relr).image.table (candidate d p e).2) := by
      simp only [issued, r.packed, (predict_correct r.valid e).1]
    have rows : (candidate d p e).1.rela = e.next p.rela := rfl
    dsimp only
    rw [sparseBatch, issued_eq, rows, keep_left]

def attempt (d : Layouts) (flag : Bool) (schedule : Scheduler)
    (i : Nat) (f : File) (e : Edit) : Option (File × Report) := do
  let s ← scan d f
  let (full, report) ← RustOrder.prepare RustOrder.reference d f e s
  let ws := select d e f s flag report full
  let (out, ok) := dispatch s.left f (schedule i ws)
  if ok then some (out,report) else none

theorem attempt_exact (static : Static d) (r : Ready d p f) (cnt : Counter d f idx p.rela)
    (size : d.relr.size < 2^64) (feasible : RustEdit.Feasible d e)
    (flag : Bool) (schedule : Scheduler) (i : Nat) :
    attempt d flag schedule i f e = Strategy.attempt d flag schedule i f e := by
  rw [attempt, Strategy.attempt, scan_exact r]
  simp only [RustOrder.prepare_exact RustOrder.stable_reference]
  simp only [Option.bind_eq_bind, Option.bind_some, RustEdit.prepare_exact .rebuild static r size e feasible,
    RustEdit.model, stage_exact r cnt]
  rw [select_exact r cnt, stage_exact r cnt]

def run (d : Layouts) (strategy : Nat → File → Bool) (schedule : Scheduler) :
    Nat → File → List Edit → Option (File × List Report)
  | _, f, [] => some (f,[])
  | i, f, e :: es => do
    let (g, report) ← attempt d (strategy i f) schedule i f e
    let (last, reports) ← run d strategy schedule (i+1) g es
    return (last, report :: reports)

theorem run_exact (static : Static d) (r : Ready d p f) (cnt : Counter d f idx p.rela)
    (size : d.relr.size < 2^64) (es : List Edit)
    (allowed : ∀ e ∈ es, Allowed d e ∧ RustEdit.Feasible d e)
    (strategy : Nat → File → Bool) (schedule : Scheduler) (i : Nat) :
    run d strategy schedule i f es = Strategy.run d strategy schedule i f es := by
  induction es generalizing p f i with
  | nil => rfl
  | cons e es ih =>
    rw [List.forall_mem_cons] at allowed
    obtain ⟨q,g,first,ready,count,_⟩ := Strategy.single static allowed.1.1 r cnt (strategy i f) schedule i
    rw [run, Strategy.run, attempt_exact static r cnt size allowed.1.2, first]
    simp only [Option.bind_eq_bind, Option.bind_some, ih ready count allowed.2]

theorem publication (static : Static d) (r : Ready d p f) (cnt : Counter d f idx p.rela)
    (size : d.relr.size < 2^64) (es : List Edit)
    (allowed : ∀ e ∈ es, Allowed d e ∧ RustEdit.Feasible d e)
    (strategy : Nat → File → Bool) (schedule : Scheduler) :
    let predicted := forecast d p es
    ∃ q g, run d strategy schedule 0 f es = some (g,predicted.2) ∧
      Result d q g ∧ Counter d g idx q.rela ∧ Strategy.Related q predicted.1 ∧
      ∀ bias ops, ops.Perm q.actions →
        Loaded d g predicted.1 bias ops ∧ applied d g bias ops = applied d g bias predicted.1.actions := by
  rw [run_exact static r cnt size es allowed]
  exact Strategy.publication static r cnt es (fun e h => (allowed e h).1) strategy schedule

end Relr.Dual.Rust
