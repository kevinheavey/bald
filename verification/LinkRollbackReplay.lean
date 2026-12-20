import IndexedList
import LinkPipeline
namespace LinkRollback.Recovery

variable {α : Type}

/-- Normal-return effects even if a destination vanishes or compensation
fails. A failed second rename can strand the old file at the backup. -/
theorem stages (old : Option α) (new : α) (undo : Bool) :
    ∀ w ∈ [] :: Mir.swap, swap old new undo w =
      if installed w then ⟨some new,if w.contains .vacant then none else old⟩
      else if w.contains .vanished then ⟨none,none⟩
      else if w.contains .undo && !undo then ⟨none,old⟩
      else ⟨old,none⟩ := by
  cases undo <;>
    simp [Mir.swap, swap, operate, installed, List.foldl]

/-- The rollback error flag alone cannot identify who owns the pathname.
Keep the explanation separate from the value even for equal byte strings. -/
inductive Cause (α : Type) where
  | absent | committed (value : α) | unremoved (value : α) | foreign (value : α)

def Cause.value : Cause α → Option α
  | .absent => none
  | .committed v | .unremoved v | .foreign v => some v

abbrev Step (α : Type) := Request α × Change α

def cause (step : Step α) : Option (Cause α) :=
  let (r,c) := step
  if installed r.trace then
    if r.commit then some (.committed r.new)
    else match c with
      | .occupied x => some (.foreign x)
      | .removeError => some (.unremoved r.new)
      | .backup _ | .linkError => some .absent
      | _ => if r.reuse || r.trace.contains .vacant then some .absent else none
  else if r.reuse || r.trace.contains .vanished || (r.trace.contains .undo && !r.undo) then
    some .absent
  else none

def display (old : Option α) : Option (Cause α) → Option α
  | none => old
  | some why => why.value

theorem revision {r : Request α} (old : Option α) (c : Change α)
    (path : r.trace ∈ [] :: Mir.swap) :
    (finish old r c).visible = display old (cause (r,c)) := by
  unfold finish staged
  rw [stages _ _ _ _ path]
  cases inst : installed r.trace
  · cases vanish : r.trace.contains .vanished <;> cases undo : r.trace.contains .undo <;>
      cases ok : r.undo <;> cases reuse : r.reuse <;>
      simp only [cause, initial, inst, vanish, undo, ok, reuse] <;> rfl
  · cases commit : r.commit
    · cases vacant : r.trace.contains .vacant <;> cases reuse : r.reuse <;> cases old <;>
        cases c <;> simp only [cause, initial, inst, vacant, commit, reuse] <;> rfl
    · simp [cause, display, Cause.value, inst, commit]

def run : Option α → List (Step α) → Option α
  | old, [] => old
  | old, (r,c)::rs => run (finish old r c).visible rs

/-- No assumption of successful compensation or successful rollback.
The most recent effective action determines the public name. -/
theorem history (old : Option α) (xs : List (Step α))
    (paths : ∀ x ∈ xs, x.1.trace ∈ [] :: Mir.swap) :
    run old xs = display old (xs.reverse.findSome? cause) := by
  induction xs generalizing old with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨r,c⟩ := x
    have rest := fun y hy => paths y (List.mem_cons_of_mem (r,c) hy)
    rw [run, ih _ rest, revision (r := r) old c (paths (r,c) (by simp)), List.reverse_cons,List.findSome?_append]
    cases xs.reverse.findSome? cause <;> cases e : cause (r,c) <;> simp [display,e]

end LinkRollback.Recovery

namespace LinkObjects.Production.Pipeline.Native
open LinkRollback

def evidence (a : Attempt) : Recovery.Step ByteArray := (a.request,a.change)

/-- Identify the cause even when a preceding compensation or retraction
failed. A null hit with no install leaves the previous origin intact. -/
theorem actual (old : Option ByteArray) (xs : List Attempt)
    (paths : ∀ a ∈ xs, a.swap ∈ [] :: Mir.swap) :
    run old xs = Recovery.display old ((xs.map evidence).reverse.findSome? Recovery.cause) := by
  have mapped : run old xs = Recovery.run old (xs.map evidence) := by
    clear paths
    induction xs generalizing old with
    | nil => rfl
    | cons a _ ih => exact ih (a.outcome old).visible
  rw [mapped]
  apply Recovery.history
  intro x hx
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp hx
  exact paths a m

private theorem witness {α β : Type} {f : α → Option β} {xs : List α} {y : β}
    (ok : xs.findSome? f = some y) : ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases e : f x with
    | none =>
      simp [e] at ok
      obtain ⟨a,m,h⟩ := ih ok
      exact ⟨a,List.mem_cons_of_mem x m,h⟩
    | some b =>
      simp [e] at ok
      exact ⟨x,by simp,by rw [e,ok]⟩

/-- Only a committed origin permits the certificate conclusion. Failure
to remove an unapproved candidate can leave it visible, so visibility
alone is insufficient. -/
theorem committed {old : Option ByteArray} {xs : List Attempt} {file : ByteArray}
    (paths : ∀ a ∈ xs, a.swap ∈ [] :: Mir.swap)
    (checks : ∀ a ∈ xs, a.success → a.Accepted)
    (lastCommit : (xs.map evidence).reverse.findSome? Recovery.cause = some (.committed file)) :
    run old xs = some file ∧ ∃ a ∈ xs, a.success ∧ a.candidate = file ∧ a.Accepted := by
  refine ⟨by rw [actual old xs paths,lastCommit]; rfl,?_⟩
  obtain ⟨s,m,e⟩ := witness lastCommit
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
  have yes : a.success ∧ a.candidate = file := by
    change Recovery.cause (a.request,a.change) = _ at e
    simp only [Recovery.cause,Attempt.request] at e
    by_cases done : installed a.swap = true
    · erw [ite_eq_left done] at e
      by_cases success : a.success = true
      · erw [ite_eq_left success] at e
        exact ⟨success,by simpa using e⟩
      · erw [ite_eq_right success] at e
        cases change : a.change <;> simp [change] at e <;> split at e <;> simp at e
    · erw [ite_eq_right done] at e
      by_cases stopped : (a.consumed || a.swap.contains .vanished || a.swap.contains .undo && !a.undo) = true
      · erw [ite_eq_left stopped] at e
        cases e
      · erw [ite_eq_right stopped] at e
        cases e
  exact ⟨a,mem,yes.1,yes.2,checks a mem yes.1⟩

end LinkObjects.Production.Pipeline.Native

open LinkRollback

private def digit (k : Nat) := (decide (k ≥ 5), k % 5)

/-- The default probe runs all three-revision histories over two storage
choices and five transaction outcomes. Identity and permission changes
follow on independent names, with and without existing output bytes. -/
private def histories (permissions : Bool) : List (List (Bool × Nat)) :=
  let triples := (List.range 1000).map fun n =>
    [digit (n / 100), digit (n / 10 % 10), digit (n % 10)]
  triples ++ [false,true].flatMap fun old =>
    [false,true].flatMap fun reuse =>
      (List.range (if permissions then 6 else 5)).filterMap fun i =>
        let k := i + 5
        if k == 7 && (!old || reuse) then none
        else some ((if old then [(false,0)] else []) ++ [(reuse,k)])

/-- Exchange is the Linux path for an existing name. Removing the working
file before commit forces the fallback renames. Empty paths model an
earlier blocked sibling or an early rollback, prior to this installation. -/
private def path (prior : Option Nat) (k : Nat) : Trace :=
  if k == 1 || k == 3 then []
  else if k == 9 then
    if prior.isSome then fallbackFailure else [.stat,.statError,.install,.err,.failed]
  else if prior.isSome then [.stat,.exists,.exchange,.swapped,.saved]
  else [.stat,.statError,.install,.installed,.vacant]

private def change : Nat → Change Nat
  | 5 | 8 => .occupied 99
  | 6 => .gone
  | 7 => .backup (some 99)
  | 10 => .removeError
  | _ => .quiet

private def covered (old : Option Nat) (r : Request Nat) :=
  letI : Decidable (Good old r) := by unfold Good Stable; infer_instance
  decide (Good old r)

-- Include the MIR failure exits which require a particular syscall
-- interleaving and cannot be forced by the filesystem probe.
private def combinations : IO Unit := do
  let mut count := 0
  let flags := [false,true]
  let changes : List (Change Nat) := [.quiet,.gone,.occupied 3,.backup none,
    .backup (some 4),.removeError,.linkError,.unlinkError]
  for old in [none,some 1] do
    for path in [] :: Mir.swap do
      for reuse in flags do
        for undo in flags do
          for commit in flags do
            for c in changes do
              let r : Request Nat := ⟨2,reuse,path,undo,commit⟩
              let why := Recovery.cause (r,c)
              unless Recovery.display old why == (finish old r c).visible do
                throw (IO.userError "visibility mismatch")
              count := count + 1
  IO.println s!"Checked {count} modeled installation and rollback combinations."

def main : IO Unit := do
  combinations
  let input ← IO.getStdin
  let mode := (← input.getLine).trimAscii.toString
  unless mode == "permissions 0" || mode == "permissions 1" do
    throw (IO.userError "expected restore_absent controls")
  let permissions := mode == "permissions 1"
  let tests := histories permissions
  let mut total := 0
  let mut errors := 0
  let mut reversals := 0
  for history in tests do
    let mut old := none
    let mut steps := []
    for (index,(reuse,k)) in history.indexed do
      let prior := if reuse then none else old
      let t := path prior k
      let r : Request Nat := ⟨index + 1,reuse,t,true,k == 0⟩
      unless covered old r do throw (IO.userError "unsupported installation assumptions")
      let after := finish old r (change k)
      let callbacks := if r.commit then 1 else if installed t && k != 4 then 2 else 0
      let expected := [prior.getD 0,(staged old r).visible.getD 0,
        after.visible.getD 0,after.saved.getD 0,after.failed.toNat,callbacks]
      let observed := (← input.getLine).trimAscii.toString
      let row := String.intercalate " " (expected.map toString)
      unless observed == row do
        throw (IO.userError s!"row {total}, request {k}, expected {row}, got {observed}")
      steps := (r,change k) :: steps
      unless Recovery.display none (steps.findSome? Recovery.cause) == after.visible do
        throw (IO.userError "wrong visible generation across rollback history")
      old := after.visible
      total := total + 1
      errors := errors + after.failed.toNat
      reversals := reversals + (callbacks == 2).toNat
  unless (← input.getLine).isEmpty do throw (IO.userError "unexpected transaction")
  IO.println s!"Matched {total} ordinary output revisions in {tests.length} histories, {errors} rollback errors, {reversals} retraction pairs."
  if permissions then IO.println "Checked denied removal and hard-link restoration with denied cleanup."
  else IO.println "Directory permissions bypassed. Skipped permission-denial controls."
