import LinkMutationFinish
import LinkPatchSettlement
import LinkWindowDecision

/-! Semantics of the checked window-only mutation loop. The outer
loop records both dirty intervals per window in either mode. It invokes
the serial copy and the (empty) refill only for unhandled operations.
The return and error exits are dealt with by the caller. -/
namespace LinkPatch.Mutation
open Aeneas Aeneas.Std Result Relr Relr.Elf Relr.Store Partition

abbrev Ranges := List (Nat × Nat)

abbrev dirty := Settlement.dirty

def serial (handled : Bool) (ops : List Copy) : Option (List Write × Ranges) := do
  Commit.ready Commit.commit Commit.fill
  let batches ← ops.mapM (fun c => if handled then some [] else Extracted.project c)
  return (batches.flatten,dirty ops)

structure Execution {α : Type} (submit : List α → List Driver.Operation)
    (fallback : Bool → List α → Option (List Write × Ranges))
    (here : Bool) (threads : Nat) (ops : List α) (sort : List Copy → List Copy)
    (input : Field.Buffer) (used : Bool) (output : Field.Buffer) (ranges : Ranges) : Prop where
  capacity : ops.length * 2 + 1 ≤ Std.Usize.max
  effect : ∃ mid ws,
    Driver.execute (Driver.project Driver.driver) here threads (submit ops) sort input =
      ok (used,mid) ∧ fallback used ops = some (ws,ranges) ∧ Field.Steps mid ws output

abbrev Writes := @Execution Copy Launch.program serial

variable {n : Nat} {ops : List Copy} {old out : ByteArray}
    {sort : List Copy → List Copy} {here : Bool} {threads : Nat}

theorem loop (safe : Parallel.prepare n ops) (handled : Bool) :
    serial handled ops =
      some (if handled then [] else ops.flatMap Copy.writes,dirty ops) := by
  have checks := (Parallel.checked safe).1
  clear safe
  unfold serial
  rw [Commit.decoded]
  simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  have rows : (ops.mapM (fun c => if handled then some [] else Extracted.project c)) =
      some (ops.map fun c => if handled then [] else c.writes) := by
    induction ops with
    | nil => rfl
    | cons c cs ih =>
      rw [List.mapM_cons,Extracted.projected c (checks c List.mem_cons_self).2.1,
        ih (fun x m => checks x (List.mem_cons_of_mem c m))]
      cases handled <;> rfl
  rw [rows]
  cases handled <;> simp [List.flatMap_def]

theorem Execution.unique {α : Type} {submit : List α → List Driver.Operation}
    {fallback : Bool → List α → Option (List Write × Ranges)} {xs : List α}
    {input a b : Field.Buffer} {used used' : Bool} {rs rs' : Ranges}
    (l : Execution submit fallback here threads xs sort input used a rs)
    (r : Execution submit fallback here threads xs sort input used' b rs') :
    used = used' ∧ a = b ∧ rs = rs' := by
  obtain ⟨m,ws,u,s,x⟩ := l.effect
  obtain ⟨m',ws',v,t,y⟩ := r.effect
  rw [u,Result.ok.injEq] at v
  cases v
  cases Option.some.inj (s.symm.trans t)
  have len := x.effect.1.trans y.effect.1.symm
  have same := x.effect.2.trans y.effect.2.symm
  refine ⟨rfl,?_,rfl⟩
  apply Slice.ext
  apply List.ext_getElem len
  intro i h k
  apply UScalar.eq_of_val_eq
  simpa only [Field.memory,List.getElem?_eq_getElem h,List.getElem?_eq_getElem k,
    Option.map_some,Option.getD_some] using congrFun same i

theorem unique {input a b : Field.Buffer} {used used' : Bool} {rs rs' : Ranges}
    (l : Writes here threads ops sort input used a rs)
    (r : Writes here threads ops sort input used' b rs') :
    used = used' ∧ a = b ∧ rs = rs' := Execution.unique l r

theorem execute (host : old.size ≤ Std.Usize.max)
    (room : ops.length * 2 + 1 ≤ Std.Usize.max)
    (safe : Parallel.prepare old.size ops) (order : Ordered (sort ops) ops)
    (wrote : ByteStore.batch old (ops.flatMap Copy.writes) = some out)
    (here : Bool) (threads : Nat) :
    ∃ fits, Writes here threads ops sort (Field.buffer old host) (eligible here threads true ops)
      (Field.buffer out fits) (dirty ops) := by
  have small : (Launch.program ops).length ≤ Std.Usize.max := by
    rw [Launch.program,List.length_map]
    omega
  obtain ⟨file,fits,serial,ran,_⟩ := Driver.parallel host small (Launch.collect safe) safe order
    here threads
  cases Option.some.inj (serial.symm.trans wrote)
  refine ⟨fits,room,?_⟩
  cases e : eligible here threads true ops with
  | true =>
    refine ⟨_,[],?_,loop safe true,.done⟩
    simpa [e] using ran
  | false =>
    obtain ⟨_,steps⟩ := Field.execute serial
      (fun w m => ((Parallel.isolation safe).2 w m).1) host
    refine ⟨_,ops.flatMap Copy.writes,?_,loop safe false,steps⟩
    simpa [e] using ran

end LinkPatch.Mutation
#print axioms LinkPatch.Mutation.execute
#print axioms LinkPatch.Mutation.unique
