import RelrColdRun

/-!
An executable implementation of the cold interpreter's file store.
Evaluating the reference file one byte at a time walks every earlier
write for every output byte. Apply the same scheduled writes to an
array instead. The equality also covers invalid layouts and failed stores.
-/
namespace Relr.Elf.Cold

open FileHistory Store

def arrayOf (b : ByteArray) := Array.ofFn (fun i : Fin b.size => (b.get i).toNat)

theorem arrayOf_exact (b : ByteArray) : asFile (arrayOf b) = bytes b := by
  funext i
  by_cases good : i < b.size
  · have bound : i < (arrayOf b).size := by simpa [arrayOf]
    simp only [asFile,Array.getElem?_eq_getElem bound,Option.getD_some,bytes,dite_eq_left good]
    simp only [arrayOf, Array.getElem_ofFn]
  · have bound : (arrayOf b).size ≤ i := by simp [arrayOf, Nat.le_of_not_lt good]
    simp [asFile,getElem?,decidableGetElem?,Nat.not_lt.mpr bound,bytes,good]

def apply (b : ByteArray) (d : Layout) {ws : List Write} (sched : Schedule ws) : Option ByteArray :=
  let ordered := sched.workers ++ serial ws sched.order
  if d.size = b.size ∧ ∀ w ∈ ordered, stop w ≤ b.size then
    some (Restart.material b.size (asFile (materialize (arrayOf b) ordered)))
  else
    let (g,ok) := dispatch d (bytes b) sched
    if ok then some (Restart.material b.size g) else none

theorem apply_exact (b : ByteArray) (d : Layout) {ws : List Write} (sched : Schedule ws) :
    apply b d sched =
      let (g,ok) := dispatch d (bytes b) sched
      if ok then some (Restart.material b.size g) else none := by
  unfold apply
  dsimp only
  split
  · rename_i h
    rw [materialize_exact _ _ (by simpa only [arrayOf, Array.size_ofFn] using h.2),
      arrayOf_exact,dispatch,h.1,(store_success _ _ _).mpr h.2]
    rfl
  · rfl

def arrayStep (slots : List Nat) (flag : Bool) (choose : Scheduler)
    (i : Nat) (b : ByteArray) (x : Dual.Edit) : Option (ByteArray × Dual.Report) := do
  let (d,s) ← Restart.boot b slots
  let (full,report) ← prepare b d s x
  let ws := Dual.Rust.select d x (bytes b) s flag report full
  let out ← apply b s.left (choose i ws)
  return (out,report)

theorem arrayStep_exact : arrayStep = advance := by
  funext slots flag choose i b x
  simp only [arrayStep, advance, apply_exact]
  cases Restart.boot b slots with
  | none => rfl
  | some z =>
    cases hp : prepare b z.1 z.2 x with
    | none => simp [hp]
    | some pair =>
      simp only [Option.bind_eq_bind, Option.bind_some,hp]
      split <;> rfl

def arrayRun (slots : List Nat) (policy : Policy) (choose : FileHistory.Scheduler) :
    Nat → ByteArray → List Dual.Edit → Option (ByteArray × List Dual.Report)
  | _, b, [] => some (b, [])
  | i, b, x::xs => do
    let (next,report) ← arrayStep slots (policy i (bytes b)) choose i b x
    let (last,log) ← arrayRun slots policy choose (i+1) next xs
    return (last,report :: log)

theorem arrayRun_exact : arrayRun = run := by
  funext slots policy choose i b xs
  induction xs generalizing i b with
  | nil => rfl
  | cons x xs ih =>
    rw [arrayRun,run,arrayStep_exact]
    simp only [ih]

end Relr.Elf.Cold
