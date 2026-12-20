import RelrOrderMirWire
import RelrRustHistory

/-!
Feed the output of the translated RELR transaction to the translated
RELA writer. The optional counter destination is looked up in the
current file, not cached while advancing the history.
-/
namespace Relr.RustOrder

open History Refinement Store FileHistory MappedHistory

def join (sort : Mir.Sorter) (d : Dual.Layouts) (f : File) (s : Dual.Snapshot)
    (e : Dual.Edit) (n : Nat) (rows : Dual.Rows) (packed : List Write) :
    Option (List Write × Dual.Report) := do
  if !(rows.all fun r => decide (r.1 < 256^8 ∧ r.2 < 256^8)) then
    return ([], .rightRefused)
  let idx := d.region.locate f Mir.countKey
  let some explicitWrites ← Mir.rebuild sort 8 (relativeRows rows) s.right e.address e.capacity idx
    | return ([], .rightRefused)
  let sites := readWire 8 false (RustEdit.bytesFrom n packed)
  let decision := Dual.verdict d e sites rows (.published n)
  return (if decision.ok then packed ++ explicitWrites else [], decision)

def complete (sort : Mir.Sorter) (d : Dual.Layouts) (f : File) (s : Dual.Snapshot)
    (e : Dual.Edit) (gone : Nat → Bool) (out : RustEdit.Mir.Result) :
    Option (List Write × Dual.Report) :=
  match out.status with
  | .published n =>
    let rows := s.rows.filter (fun r => !gone r.1) ++
      (out.remaining.getD []).map (fun r => (r.site, r.addend % modulus 8)) ++ e.explicitRows
    join sort d f s e n rows out.writes
  | failure => some ([], .leftRefused failure)

def prepare (sort : Mir.Sorter) (d : Dual.Layouts) (f : File) (e : Dual.Edit) (s : Dual.Snapshot) :
    Option (List Write × Dual.Report) :=
  match command 8 s.left e.request with
  | .patch gone rs mapped cap =>
    (RustEdit.fileTransaction (RustTables.raw d.region d.relr f) s.left e.request.destination
      cap gone rs mapped []).bind (complete sort d f s e gone)
  | _ => none

variable {sort : Mir.Sorter}

theorem join_exact (stable : Stable sort) (d : Dual.Layouts) (f : File)
    (s : Dual.Snapshot) (e : Dual.Edit) (n : Nat) (rows : Dual.Rows) (ws : List Write) :
    let sites := readWire 8 false (RustEdit.bytesFrom n ws)
    let decision := Dual.verdict d e sites rows (.published n)
    join sort d f s e n rows ws =
      some (if decision.ok then ws ++ RustEdit.rightWrites .rebuild d f s.right e rows else [], decision) := by
  dsimp only
  unfold join
  by_cases valid : (rows.all fun r => decide (r.1 < 256^8 ∧ r.2 < 256^8)) = true
  · have ok : Dual.Representable rows := by
      simpa only [Dual.Representable, List.all_eq_true, decide_eq_true_eq] using valid
    simp only [valid, Bool.not_true, Bool.false_eq_true, ite_false, rebuild_exact stable _ _ _ ok]
    by_cases fits : 24 * rows.length ≤ e.capacity
    · rw [ite_eq_left fits]
      rfl
    · simp [fits, Dual.verdict, Dual.screen, Dual.Report.ok]
  · simp only [Bool.eq_false_iff.mpr valid, Dual.verdict, Dual.screen, Bool.and_false, Bool.false_and]
    rfl

theorem complete_exact (stable : Stable sort) (d : Dual.Layouts) (f : File)
    (s : Dual.Snapshot) (e : Dual.Edit) (gone : Nat → Bool) (out : RustEdit.Mir.Result) :
    complete sort d f s e gone out = some (RustEdit.complete .rebuild f d e s gone out) := by
  unfold complete RustEdit.complete
  cases out.status <;> first | rfl | apply join_exact stable

theorem prepare_exact (stable : Stable sort) (d : Dual.Layouts) (f : File)
    (e : Dual.Edit) (s : Dual.Snapshot) :
    prepare sort d f e s = RustEdit.prepare .rebuild d f e s := by
  unfold prepare RustEdit.prepare
  cases command 8 s.left e.request with
  | patch gone rs mapped cap =>
    dsimp only
    cases RustEdit.fileTransaction (RustTables.raw d.region d.relr f) s.left e.request.destination
      cap gone rs mapped [] with
    | none => rfl
    | some out => exact complete_exact stable _ _ _ _ _ _
  | _ => rfl

def run (sort : Mir.Sorter) (d : Dual.Layouts) (schedule : Scheduler) :
    Nat → File → List Dual.Edit → Option Dual.Output
  | _, file, [] => some ⟨file, [], []⟩
  | i, file, e :: es => do
    let s ← Dual.scan d file
    let (ws, result) ← prepare sort d file e s
    let order := schedule i ws
    let (g, ok) := dispatch s.left file order
    if !ok then none else
      let out ← run sort d schedule (i+1) g es
      return ⟨out.file, result :: out.log, (order.workers ++ serial ws order.order) ++ out.trace⟩

theorem run_exact (stable : Stable sort) (d : Dual.Layouts) (schedule : Scheduler)
    (i : Nat) (f : File) (es : List Dual.Edit) :
    run sort d schedule i f es = RustEdit.run .rebuild d schedule i f es := by
  induction es generalizing i f with
  | nil => rfl
  | cons e es ih => simp only [run, RustEdit.run, prepare_exact stable, ih]

theorem publication (stable : Stable sort) {d : Dual.Layouts} {p : Dual.Plan}
    {f : File} {idx : Option Nat} (static : Dual.Static d) (r : Dual.Ready d p f)
    (cnt : Dual.Rebuild.Counter d f idx p.rela) (es : List Dual.Edit)
    (allowed : ∀ e ∈ es, Dual.Allowed d e ∧ RustEdit.Feasible d e) (limit : d.relr.size < 2^64)
    (schedule : Scheduler) (i : Nat) :
    let v := Dual.forecast d p es
    let writes := Dual.Rebuild.log d idx p es
    let final := queue f writes
    Dual.Result d v.1 final ∧ Dual.Rebuild.Counter d final idx v.1.rela ∧
      ∃ trace, run sort d schedule i f es = some ⟨final, v.2, trace⟩ ∧
        ∀ a, events a trace = events a writes := by
  obtain ⟨_, result, counter, _⟩ := Dual.Rebuild.publication static r cnt es
    (fun e he => (allowed e he).1) schedule i
  rw [run_exact stable]
  exact ⟨result, counter, RustEdit.rebuilt static r cnt es allowed limit schedule i⟩

end Relr.RustOrder
