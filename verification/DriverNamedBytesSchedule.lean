import DriverAppliedJobs

/-! Recover the five output jobs from the bytes returned by the driver.
The input worker can pause between inputs and notes. Thus one schedule
realizes the six serial stages even before proving store separation.
This is an existence proof, not a claim about which worker ran first. -/
namespace DriverNamedBytes
open LinkRoutes DriverJobJoin DriverAppliedJobs

private theorem issue (i : Nat) (xs : Stores) (q : Queue) (rest : List Action)
    (tail : List Event) (slot : q[i]? = some (xs.map some ++ rest))
    (done : joined (q.set i rest) tail = true) :
    joined q (xs.map (fun x => (i,some x)) ++ tail) = true := by
  induction xs generalizing q with
  | nil =>
    simp only [List.map_nil,List.nil_append] at slot ⊢
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp slot
    rwa [← eq,List.set_getElem_self lt] at done
  | cons x xs ih =>
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp slot
    have more := ih (q.set i (xs.map some ++ rest))
      (List.getElem?_set_self bound) (by rwa [List.set_set])
    simp [joined,slot,more]

/-- The dynamic and frame workers can defer just their return tokens.
All five returns are consumed, even for empty jobs. -/
theorem realize (one : Content) (dynamic frames tables headers : Stores) (initial : ByteArray) :
    ∃ ticks log, applyJobs [one.inputs ++ one.notes,dynamic,frames,tables,headers]
      initial ticks = some (log,
        write (write (write (write (write (write initial one.inputs) dynamic) frames)
          one.notes) tables) headers) := by
  let es : List Event :=
    one.inputs.map (fun x => (0,some x)) ++
    (dynamic.map (fun x => (1,some x)) ++
    (frames.map (fun x => (2,some x)) ++
    (one.notes.map (fun x => (0,some x)) ++
    (tables.map (fun x => (3,some x)) ++
    (headers.map (fun x => (4,some x)) ++
    [(0,none),(1,none),(2,none),(3,none),(4,none)])))))
  have ok : joined (jobs [one.inputs ++ one.notes,dynamic,frames,tables,headers]) es = true := by
    apply issue 0 one.inputs _ (one.notes.map some ++ [none]) _ (by simp [jobs])
    apply issue 1 dynamic _ [none] _ rfl
    apply issue 2 frames _ [none] _ rfl
    apply issue 0 one.notes _ [none] _ rfl
    apply issue 3 tables _ [none] _ rfl
    apply issue 4 headers _ [none] _ rfl
    rfl
  have h := (realizable initial).mp ok
  rw [visible_eq] at h
  refine ⟨dispatch es,es,?_⟩
  simpa [es,stores,List.filterMap_map,Function.comp_def,write_append] using h

#print axioms realize
end DriverNamedBytes
