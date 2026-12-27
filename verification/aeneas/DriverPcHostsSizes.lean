import DriverPcWritableRoute

/-! Empty sections can change file offsets during assignment. Their
sizes, used by the later empty-section filter, survive both passes. -/
open Aeneas Aeneas.Std Result
namespace DriverPcHosts
open LoadStage DefaultCalls
open scoped DriverAddressPass.Route

theorem sizes {p i xs ys ss after v n o a scan last}
    (pass : DriverPcWritable.Pass p i xs ys ss after v n o a scan last) :
    i.order.val.map (fun id => (ys.val[LoadBody.number id]?).map (·.size)) =
      ss.map (fun s => some s.size) := by
  obtain ⟨T,_,tests⟩ := RelroTests.tests o.now
  obtain ⟨out,final_,_,bss,ts,eq,loads,_,_,files,_⟩ :=
    DefaultStage.assigned (pass.batch.ready pass.image) T tests pass.group
      (DefaultStage.vec_val back v) pass.placed.run pass.placed.low
  have same := congrArg (over taken) eq
  rw [DefaultStage.taken_given,DefaultStage.taken_given] at same
  subst final_
  obtain ⟨pick,chosen,choice,_⟩ := PaddedBss.found xs o.word
  have found := DefaultStage.inj (chosen.symm.trans loads.chosen)
  subst pick
  have none_ : bss = none := by
    rcases choice with e|c
    · exact e
    cases bss with
    | none => rfl
    | some k =>
      obtain ⟨s,e,h,_⟩ := c.1 k rfl
      exact absurd h (pass.batch.pad s (pass.batch.mem _ (List.mem_of_getElem? e)))
  have moved := DefaultStage.moved files
  have back_ : over unfiled (over filed ys) = ys := over_over (fun _ => rfl) _
  rw [back_] at moved
  have len : ys.val.length = out.val.length := by simpa using moved.1
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map,List.getElem?_map]
  by_cases lt : k < ss.length
  swap
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt lt),
      List.getElem?_eq_none (by rw [pass.batch.row.length]; omega)]
    rfl
  have inOrder : k < i.order.val.length := by rwa [pass.batch.row.length]
  have idx := List.getElem?_eq_getElem inOrder
  have src := List.getElem?_eq_getElem lt
  have dst := List.getElem?_eq_getElem (show k < ts.length by rwa [loads.keeps.1])
  have size := loads.padded k _ _ src dst (by
    rintro ⟨_,_,h⟩
    change bss.map _ = some _ at h
    rw [none_] at h
    cases h)
  have get := congrArg (·[k]?) loads.row.row
  simp only [List.getElem?_map,idx,dst,Option.map_some,Option.some.injEq] at get
  have valid := (List.getElem?_eq_some_iff.mp get).1
  have here := List.getElem?_eq_getElem (show LoadBody.number i.order.val[k] < ys.val.length by rwa [len])
  have kept := (moved.2 _ _ _ (by rw [List.getElem?_map,get]; rfl)
    (by rw [List.getElem?_map,here]; rfl)).1
  rw [idx,src,Option.map_some,Option.map_some,here,Option.map_some]
  exact congrArg (fun x => some (some x)) (congrArg (fun s : Out.Section => s.size) kept |>.trans size)

#print axioms sizes
end DriverPcHosts
