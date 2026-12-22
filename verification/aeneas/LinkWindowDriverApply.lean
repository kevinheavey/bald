import LinkWindowDriverControl
import LinkWindowExecution

/-! Interpretation of the checked driver. Operations with extra slack or
other variants cannot be collapsed to a window-only program. A failed
inspection, insufficient work, or an overlapping pair leaves the buffer
intact. The externally supplied sort must permute the nonempty slices. -/
namespace LinkPatch.Driver
open Aeneas Aeneas.Std Result Workers Relr Relr.Store Partition

inductive Operation where
  | window (c : Copy) (slotEnd : Nat)
  | rewrites | gaps | field | resize

def inspect (limit : Nat) : Operation → Option Copy
  | .window c slot => if slot != finish c || finish c > limit then none else some c
  | _ => none

def collect (limit : Nat) (xs : List Operation) := xs.mapM (inspect limit)

theorem exactInputs {n xs ops} (ok : collect n xs = some ops) :
    xs = ops.map (fun c => Operation.window c (finish c)) ∧
    ∀ c ∈ ops, finish c ≤ n := by
  unfold collect at ok
  induction xs generalizing ops with
  | nil => cases ok; simp
  | cons x xs ih =>
    cases x with
    | window c slot =>
      by_cases good : slot = finish c ∧ finish c ≤ n
      · cases good.1
        simp only [List.mapM_cons,inspect,bne_self_eq_false,Bool.false_or,decide_eq_true_eq,
          gt_iff_lt,ite_eq_right (Nat.not_lt.mpr good.2)] at ok
        cases h : xs.mapM (inspect n) with
        | none => simp [h] at ok
        | some cs =>
          simp [h] at ok
          subst ops
          obtain ⟨eq,all⟩ := ih h
          exact ⟨by simp [eq],List.forall_mem_cons.mpr ⟨good.2,all⟩⟩
      · have deny : slot != finish c || finish c > n := by
          simp; omega
        simp [List.mapM_cons,inspect,deny] at ok
    | _ => simp [List.mapM_cons,inspect] at ok

def execute (rule : Option Nat) (here : Bool) (threads : Nat) (xs : List Operation)
    (sort : List Copy → List Copy) (b : Block) : Result (Bool × Block) :=
  match rule with
  | none => fail .panic
  | some minimum =>
    let available := decide (PatchSplit.MIN_PATCHES.val ≤ xs.length) && here && decide (minimum ≤ threads)
    if !available then ok (false,b)
    else match collect b.val.length xs with
      | none => ok (false,b)
      | some ops => do
        let enoughBytes ← enough ops
        let cs := sort ops
        if !enoughBytes || !neighbors cs then ok (false,b)
        else
          let out ← run cs 0 b
          ok (true,out)

variable {old out : ByteArray} {ops : List Copy} {xs : List Operation} {b : Block}
    {sort : List Copy → List Copy} {here : Bool} {k : Nat}

theorem refuse (bad : collect b.val.length xs = none) :
    execute (project driver) here k xs sort b = ok (false,b) := by
  rw [projected]
  simp only [execute,bad]
  split <;> rfl

theorem connect (read : collect b.val.length xs = some ops) :
    execute (project driver) here k xs sort b = attempt here k true ops (sort ops) b := by
  have len : xs.length = ops.length := by rw [(exactInputs read).1,List.length_map]
  rw [projected]
  simp [execute,PatchSplit.MIN_PATCHES,read,attempt,pool,len]

private theorem accumulated (cs : List Copy) (n : Std.Usize) : ∃ k, accumulate cs n = ok k := by
  induction cs generalizing n with
  | nil => exact ⟨n,rfl⟩
  | cons c cs ih =>
    obtain ⟨k,wrote,_⟩ := Workers.total n (index c.input.length) (index (holes c.windows))
    obtain ⟨r,rest⟩ := ih k
    exact ⟨r,by simp [accumulate,wrote,rest]⟩

theorem overlap (host : old.size ≤ Std.Usize.max) (read : collect old.size xs = some ops)
    (order : Ordered (sort ops) ops) (bad : ¬(Parallel.tasks ops).Pairwise Parallel.Separated) :
    execute (project driver) here k xs sort (Field.buffer old host) = ok (false,Field.buffer old host) := by
  have unsafeRanges := Bool.eq_false_iff.mpr (mt (sorted order.1 order.2).mp bad)
  obtain ⟨n,work⟩ := accumulated ops 0#usize
  have budget := Workers.cutoff (index (Parallel.tasks ops).length) n
  rw [connect (ops := ops) (by rw [Field.buffer_size]; exact read)]
  simp [attempt,enough,work,budget,unsafeRanges]

theorem parallel (host : old.size ≤ Std.Usize.max) (small : xs.length ≤ Std.Usize.max)
    (read : collect old.size xs = some ops) (safe : Parallel.prepare old.size ops)
    (order : Ordered (sort ops) ops) (here : Bool) (k : Nat) :
    ∃ out fits, ByteStore.batch old (ops.flatMap Copy.writes) = some out ∧
      execute (project driver) here k xs sort (Field.buffer old host) =
        ok (if eligible here k true ops then (true,Field.buffer out fits)
          else (false,Field.buffer old host)) ∧
      ∀ stride schedule, List.Perm schedule (splitAll stride (ops.flatMap Copy.writes)) →
        ByteStore.batch old schedule = some out := by
  rw [(exactInputs read).1,List.length_map] at small
  obtain ⟨file,h,serial,ran,all⟩ := Workers.complete host small safe here k true
  rw [connect (ops := ops) (by rw [Field.buffer_size]; exact read)]
  exact ⟨file,h,serial,ran _ order,all⟩

end LinkPatch.Driver
#print axioms LinkPatch.Driver.exactInputs
#print axioms LinkPatch.Driver.refuse
#print axioms LinkPatch.Driver.overlap
#print axioms LinkPatch.Driver.parallel
