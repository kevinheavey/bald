import DriverAppliedJobs
import SharedWrites

/-!
Relate the driver job order to the scheduler model used by the Aeneas
proofs. A job remains in the list when it has no stores left. Returns
belong to the driver's barrier and have no table effect.

At the Rust boundary one still needs the actual job payloads, valid
nonconflicting accesses, a linearization preserving each job's order, and
visibility after the join. The logical bald_par.settled uses choice.
Its executable replacement cannot serve as a runtime observation.
-/
namespace DriverSharedDispatch
open LinkRoutes DriverJobJoin SharedWrites

variable {jobs : List Stores} {writes : Stores}

/-- Merge one more writer into the scheduler, retaining the slot even
when that writer finishes before all the others. -/
private theorem merge {one rest : Stores} (order : LinkSchedule.Interleave one rest writes)
    (tail : Interleaves jobs rest) : Interleaves (one :: jobs) writes := by
  induction order generalizing jobs with
  | nil =>
    cases tail with
    | done empty => exact .done fun t m => (List.mem_cons.mp m).elim id (empty t)
  | left _ ih => exact .next (before := []) (ih tail)
  | right _ ih =>
    cases tail with
    | @next before _ _ _ _ more => exact .next (before := _ :: before) (ih more)

theorem shared (h : Mixed jobs writes) : Interleaves jobs writes := by
  induction h with
  | nil => exact .done (by simp)
  | cons _ order ih => exact merge order ih

/-- Recover the job index at every scheduler step. Once no stores
remain, issue all outstanding returns, even for initially empty jobs. -/
theorem logOfOrder (order : Interleaves jobs writes) :
    ∃ es, joined (DriverJobJoin.jobs jobs) es = true ∧ stores es = writes := by
  induction order with
  | @done ts empty =>
    have ok := ordered_joined (DriverJobJoin.jobs ts)
    refine ⟨_,ok,List.eq_nil_iff_forall_not_mem.mpr ?_⟩
    intro x mx
    obtain ⟨t,mt,hit⟩ := mixed_mem (DriverJobJoin.mixed ok) x mx
    rw [empty t mt] at hit
    contradiction
  | @next before w rest after ws _ ih =>
    obtain ⟨es,ok,rfl⟩ := ih
    refine ⟨(before.length,some w) :: es,?_,rfl⟩
    simpa [joined,DriverJobJoin.jobs,List.set_append] using ok

/-- Every scheduler order has a complete driver execution with exactly
those stores and the same initial file. -/
theorem execute (order : Interleaves jobs writes) (initial : ByteArray) :
    ∃ ticks es, DriverAppliedJobs.applyJobs jobs initial ticks =
      some (es,write initial writes) ∧ stores es = writes := by
  obtain ⟨es,ok,rfl⟩ := logOfOrder order
  refine ⟨DriverAppliedJobs.dispatch es,es,?_,rfl⟩
  rw [← visible_eq]
  exact (DriverAppliedJobs.realizable initial).mp ok

/-- The scheduler and the driver allow exactly the same orders of stores,
also for repeated addresses and families containing empty slots. -/
theorem orders : Interleaves jobs writes ↔ Mixed jobs writes := by
  refine ⟨fun h => ?_,shared⟩
  obtain ⟨es,ok,rfl⟩ := logOfOrder h
  exact DriverJobJoin.mixed ok

/-- Both libraries use total updates. Bounds are established separately
so a silently ignored update cannot count as a valid memory access. -/
theorem cells (b : ByteArray) (xs : Stores) :
    SharedWrites.run b.data.toList xs = (write b xs).data.toList := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change SharedWrites.run (b.data.toList.set x.1 x.2) xs = (write (store b x) xs).data.toList
    rw [← ih]
    simp [store]

variable {b out : ByteArray} {ticks : List (Option Nat)} {es : List Event}

theorem eventOrder (exec : DriverAppliedJobs.applyJobs jobs b ticks = some (es,out)) :
    Interleaves jobs (stores es) ∧ SharedWrites.run b.data.toList (stores es) = out.data.toList := by
  obtain ⟨mix,image,_⟩ := DriverAppliedJobs.interleaving exec
  exact ⟨shared mix,by rw [cells,← image]⟩

/-- Publish precisely the predicate of SharedWrites.settled_exact,
including cells with no owner. -/
def published (ts : List Stores) (initial : ByteArray) :=
  bald_par.settled (fun n => Left ts initial.data.toList n ∧
    ∀ a, (∀ t ∈ ts, ∀ w ∈ t, w.1 ≠ a) → n[a]? = initial.data.toList[a]?)

/-- The observed driver image is the exact published table. Every store
is in range, and the read at its target agrees with its owner's final
read, including when that owner overwrote the target. -/
theorem publication (exec : DriverAppliedJobs.applyJobs jobs b ticks = some (es,out))
    (fits : DriverFreshZeros.Bounded b.size jobs) (apart : LinkRoutes.Apart jobs) :
    published jobs b = .ok out.data.toList ∧ out.size = b.size ∧
    (∀ x ∈ stores es, x.1 < b.size ∧ ∃ t ∈ jobs, x ∈ t ∧
      ∃ v, out.data[x.1]? = some v ∧ (write b t).data[x.1]? = some v) ∧
    ∀ a, (∀ t ∈ jobs, ∀ w ∈ t, w.1 ≠ a) → out.data[a]? = b.data[a]? := by
  obtain ⟨order,image⟩ := eventOrder exec
  have exactTable := settled_exact apart order b.data.toList
  obtain ⟨len,owner,free⟩ := settles apart order b.data.toList
  rw [image] at exactTable len owner free
  simp only [Array.length_toList] at len
  refine ⟨exactTable,len,?_,?_⟩
  · intro x mx
    obtain ⟨t,mt,mw⟩ := nowhere order x mx
    have bound := fits t mt x mw
    have same := owner t mt x mw
    rw [cells] at same
    simp only [Array.getElem?_toList] at same
    have lt : x.1 < out.data.size := by
      rw [len]
      exact bound
    exact ⟨bound,t,mt,mw,_,Array.getElem?_eq_getElem lt,
      same.symm.trans (Array.getElem?_eq_getElem lt)⟩
  · intro a h
    simpa only [Array.getElem?_toList] using free a h

/-- Even a runner using a different legal order publishes the same bytes. -/
theorem runner (exec : DriverAppliedJobs.applyJobs jobs b ticks = some (es,out))
    (apart : LinkRoutes.Apart jobs) (order : Interleaves jobs writes) :
    SharedWrites.run b.data.toList writes = out.data.toList := by
  obtain ⟨actual,image⟩ := eventOrder exec
  have same := (settled_exact apart order b.data.toList).symm.trans
    (settled_exact apart actual b.data.toList)
  exact (Aeneas.Std.Result.ok_injective same).trans image

#print axioms shared
#print axioms logOfOrder
#print axioms execute
#print axioms orders
#print axioms cells
#print axioms eventOrder
#print axioms publication
#print axioms runner
end DriverSharedDispatch
