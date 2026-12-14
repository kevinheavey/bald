import RelrRevisionExecute

/-!
A refusal is an identity on the entire byte array, independently of
source predictions. The statement applies to any completed interpreter
step, without assuming successful validation of the starting checkpoint.
-/
namespace Relr.Elf.Cold

open Store FileHistory Dual

theorem material_bytes (b : ByteArray) : Restart.material b.size (bytes b) = b := by
  have back := Restart.restore (Restart.finite_bytes b)
  have size := Restart.material_size b.size (bytes b)
  generalize Restart.material b.size (bytes b) = c at *
  cases b with | mk bs =>
  cases c with | mk cs =>
  congr 1
  apply Array.ext _ _ size
  intro i hi hj
  have eq := congrFun back i
  simp only [bytes, dif_pos (show i < (ByteArray.mk cs).size from hi),
    dif_pos (show i < (ByteArray.mk bs).size from hj)] at eq
  change cs[i].toNat = bs[i].toNat at eq
  generalize cs[i] = x at *
  generalize bs[i] = y at *
  cases x; cases y; congr 1; exact Fin.ext eq

private theorem discarded {b : ByteArray} {d : Layouts} {s : Snapshot}
    {e : Dual.Edit} {ws : List Write} {r : Report}
    (ok : prepare b d s e = some (ws,r)) (no : r.ok = false) : ws = [] := by
  unfold prepare at ok
  simp only [Option.bind_eq_bind] at ok
  cases h : RustImage.restore b.size (bytes b) with
  | none => simp [h] at ok
  | some img =>
    simp only [h,Option.some_bind] at ok
    split at ok <;> try contradiction
    rename_i gone rs mapped cap _
    cases v : RustEdit.fileTransaction img s.left e.request.destination cap gone rs mapped [] with
    | none => simp [v] at ok
    | some out =>
      simp only [v,Option.some_bind,RustOrder.complete_exact RustOrder.stable_reference,
        Option.some.injEq,RustEdit.complete] at ok
      split at ok <;> cases ok <;> first | rfl | exact if_neg (by rw [no]; decide)

private theorem empty (l : Layout) (f : File) (scheduler : Schedule []) :
    dispatch l f scheduler = (f,true) := by
  rw [dispatch,store_scheduled _ _ _ _ scheduler.perm scheduler.sorted _ _ scheduler.parallel (by simp)]
  rfl

theorem rollback {slots : List Nat} {flag : Bool} {choose : Scheduler} {i : Nat}
    {b c : ByteArray} {x : Dual.Edit} {r : Report}
    (ok : advance slots flag choose i b x = some (c,r)) (no : r.ok = false) :
    c = b := by
  unfold advance at ok
  simp only [Option.bind_eq_bind] at ok
  cases h : Restart.boot b slots with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨d,s⟩ := pair
    simp only [h,Option.some_bind] at ok
    cases p : prepare b d s x with
    | none => simp [p] at ok
    | some pair =>
      obtain ⟨ws,report⟩ := pair
      simp only [p,Option.some_bind] at ok
      have same : report = r := by split at ok <;> simp_all only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq]
      subst report
      have nil := discarded p no
      have skipped : Dual.Rust.select d x (bytes b) s flag r ws = [] := by
        simp [Dual.Rust.select,Strategy.use,no,nil]
      rw [skipped,empty] at ok
      simp only [if_true,material_bytes,Option.some.injEq,Prod.mk.injEq] at ok
      exact ok.1.symm

theorem refused_history {slots : List Nat} {policy : Policy} {choose : Scheduler} {i : Nat}
    {b c : ByteArray} {xs : List Dual.Edit} {log : List Report}
    (ok : run slots policy choose i b xs = some (c,log))
    (no : ∀ r ∈ log, r.ok = false) : c = b := by
  induction xs generalizing b i log with
  | nil => rw [run] at ok; cases ok; rfl
  | cons x xs ih =>
    rw [run] at ok
    cases step : advance slots (policy i (bytes b)) choose i b x with
    | none => simp [step] at ok
    | some pair =>
      obtain ⟨mid,r⟩ := pair
      simp only [step,Option.bind_eq_bind,Option.some_bind] at ok
      cases later : run slots policy choose (i+1) mid xs with
      | none => simp [later] at ok
      | some pair =>
        obtain ⟨last,rest⟩ := pair
        rw [later] at ok
        cases ok
        obtain ⟨first,tail⟩ := List.forall_mem_cons.mp no
        exact (ih later tail).trans (rollback step first)

end Relr.Elf.Cold

namespace Relr.Revision
open Elf

/-- Default policy uses the original two file extents throughout.
Shrinking a table leaves its initial space available for the next job.
The regular proposal guards still check the placements. -/
def within (s : Start) (inputs : List ByteArray) : Job :=
  let packed := s.view.image.relr
  let explicit := s.view.image.other
  ⟨inputs, (packed.map Table.address).getD 0, (packed.map Table.size).getD 0,
    (explicit.map Table.address).getD 0, (explicit.map Table.size).getD 0⟩

/-- No manifest, external layout, capacity, or edit witness. The result
contains one decision per source revision, with none for a skipped job. -/
def relink (b : ByteArray) (inputs : List ByteArray) (revisions : List (List ByteArray)) :
    Option (ByteArray × List (Option Dual.Report)) := do
  let s ← start b inputs
  if !headers b s.layout then none else
    let program := build b s.layout (fun _ => .delta) 0 s.plan (revisions.map (within s))
    let (final,_) ← Cold.arrayRun s.layout.relr.fields (fun _ _ => true)
      (fun _ => FileHistory.defaultSchedule (2^21)) 0 b program.edits
    return (final,program.events.map (fun e => e.map Prod.snd))

theorem from_bytes {b : ByteArray} {inputs : List ByteArray} {s : Start}
    (init : start b inputs = some s) (clear : headers b s.layout)
    (revisions : List (List ByteArray)) :
    let events := forecast b s.layout s.plan (revisions.map (within s))
    let log := events.map fun e => e.map Prod.snd
    ∃ final e, relink b inputs revisions = some (final,log) ∧
      log.length = revisions.length ∧ final.size = b.size ∧
      Certified final (active (s.binding inputs) events) e ∧
      ((∀ r ∈ reports events, r.ok = false) → final = b) := by
  let js := revisions.map (within s)
  let choice : Choice := fun _ => .delta
  let policy : Cold.Policy := fun _ _ => true
  let choose : FileHistory.Scheduler := fun _ => FileHistory.defaultSchedule (2^21)
  obtain ⟨final,e,size,done,cert⟩ := end_to_end init clear js choice policy
  have raw := done choose
  rw [execute_eq init clear] at raw
  refine ⟨final,e,?_,?_,size,cert,Cold.refused_history raw⟩
  · have eq := decisions b choice 0 (start_sound init).ready.valid (q := s.plan) ⟨rfl,rfl,rfl⟩ js
    simp only [relink,init,Option.bind_eq_bind,Option.some_bind,clear,Bool.not_true,
      Bool.false_eq_true,if_false,Cold.arrayRun_exact]
    change (Cold.run s.layout.relr.fields policy choose 0 b (build b s.layout choice 0 s.plan js).edits
      >>= _) = _
    rw [raw]
    simp only [Option.some_bind, Option.pure_def]
    exact congrArg (fun es : List Event => some (final,es.map (fun ev => ev.map Prod.snd))) eq
  · simp only [List.length_map,length]

end Relr.Revision
