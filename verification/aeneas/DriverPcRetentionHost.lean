import DriverPcHostsVector
import DriverPcHostsSizes

/-! Read the name of a host from the actual post-placement slice.
The order lists output IDs, which need not be storage indices in order. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
namespace DriverPcRetentionHost
open LoadStage DefaultCalls
open scoped DriverAddressPass.Route

/-- The layout pass preserves names. The unloaded section pass can
update even an empty section's offset, but also preserves the name. -/
theorem nameAt {p i xs ys ss after v n o a scan last}
    (pass : DriverPcWritable.Pass p i xs ys ss after v n o a scan last)
    {k : Nat} {id : LoadBody.Id} {t : Step.Section}
    (slot : i.order.val[k]? = some id) (source : ss[k]? = some t) :
    ∃ s, ys.val[LoadBody.number id]? = some s ∧ s.name = t.name := by
  obtain ⟨T,_,tests⟩ := RelroTests.tests o.now
  obtain ⟨out,final_,_,_,ts,eq,loads,_,_,files,_⟩ :=
    DefaultStage.assigned (pass.batch.ready pass.image) T tests pass.group
      (DefaultStage.vec_val back v) pass.placed.run pass.placed.low
  have same := congrArg (over taken) eq
  rw [DefaultStage.taken_given,DefaultStage.taken_given] at same
  subst final_
  have moved := DefaultStage.moved files
  have back_ : over unfiled (over filed ys) = ys := over_over (fun _ => rfl) _
  rw [back_] at moved
  have len : ys.val.length = out.val.length := by simpa using moved.1
  have lt : k < ts.length := by
    rw [loads.keeps.1]
    exact (List.getElem?_eq_some_iff.mp source).1
  have dst := List.getElem?_eq_getElem lt
  have get := congrArg (·[k]?) loads.row.row
  simp only [List.getElem?_map,slot,dst,Option.map_some,Option.some.injEq] at get
  have valid := (List.getElem?_eq_some_iff.mp get).1
  have here := List.getElem?_eq_getElem (show LoadBody.number id < ys.val.length by rwa [len])
  have kept := (moved.2 _ _ _ (by rw [List.getElem?_map,get]; rfl)
    (by rw [List.getElem?_map,here]; rfl)).1
  exact ⟨_,here,(congrArg (fun s : Out.Section => s.name) kept).trans
    (loads.near.names k t _ source dst)⟩

/-- A zero-size lookup succeeds at the third ID. It observes the name
of the serial .bss, so the retention closure sees a real section. -/
theorem bss {i xs ys after v n o a scan last}
    (pass : DriverPcWritable.Pass PC.program i xs ys DriverPcHosts.Actual.ordered after v n o a scan last)
    (id : LoadBody.Id) (e : i.order.val[2]? = some id) :
    ∃ s, ys.val[LoadBody.number id]? = some s ∧ s.size = 0#u64 ∧
      OutputNames.bytes s.name = LinkReserved.ascii ".bss" := by
  obtain ⟨s,here,title⟩ := nameAt pass e
    (show DriverPcHosts.Actual.ordered[2]? =
      some (DriverPcWritable.ranked false DriverPcHosts.Actual.tail) from rfl)
  have h := congrArg (·[2]?) (DriverPcHosts.sizes pass)
  rw [List.getElem?_map,e] at h
  have size : (ys.val[LoadBody.number id]?).map (·.size) = some 0#u64 := Option.some.inj h
  rw [here,Option.map_some] at size
  refine ⟨s,here,Option.some.inj size,?_⟩
  rw [title]
  change OutputNames.bytes LayoutExample.bss.name = _
  decide +kernel

#print axioms nameAt
#print axioms bss
end DriverPcRetentionHost
