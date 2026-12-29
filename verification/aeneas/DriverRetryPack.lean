import DriverRetryCopy

/-! The observations at the finish return, before the retry decision.
Compile after DriverRetryCopy with the same DriverRetryCopyMir for each
profile. The section list is the entire assignment result in storage
order. The scans are the results visited by the zip in dyn-inputs, in
visit order. The history is ghost data. Only its fold lives in Got. -/
namespace DriverRetryPack
open SystemLink.Stages
open DriverRetryCopy (Fields Returns)

variable {S G E D B T A R X : Type}

/-- Project the successful iterations in bald-layout-dyn-inputs/src/inputs.rs.
The caller still has to identify the prepared GOT with this collection. -/
def collect (flag : R → Bool) (results : List R) : Bool :=
  results.foldl (fun acc scan => acc && !flag scan) true

/-- Supply the retry reader's four fields from the returned aggregate
and the original scan history. The reader supplies the unrelated fields,
including the separate header id. Keep the physical GOT bit alongside
the reader so its agreement with the history is a proof obligation. -/
def read (place : S → Place) (plan : E → Option A) (clear : G → Bool)
    (flag : R → Bool) (results : List R) (image : LayoutImage)
    (make : LayoutImage → Option Unit → Option Unit → List Bool → X)
    (r : Fields S G E B) : X × Bool :=
  (make {image with places := (r.outsecs.map place).toArray}
    (r.info.map fun _ => ()) ((plan r.eh).map fun _ => ()) (results.map flag), clear r.got)

variable {tag : D → Option T} {box : D → B} {ys : List S} {got : G} {eh : E}
  {r : Fields S G E B} {results : List R}

/-- Normalize any retry reader on the actual result of finish. No
postcondition on the returned sections, plan, dynamic info or GOT is
required. In particular the list of flags is never inferred from a Bool. -/
theorem returned (place : S → Place) (plan : E → Option A) (clear : G → Bool)
    (flag : R → Bool) (image : LayoutImage)
    (make : LayoutImage → Option Unit → Option Unit → List Bool → X)
    (run : Returns tag box ⟨ys,got,eh,none⟩ r)
    (plain : plan eh = none) (collected : clear got = collect flag results) :
    read place plan clear flag results image make r =
      (make {image with places := (ys.map place).toArray} none none (results.map flag),
       (results.map flag).foldl (fun acc b => acc && !b) true) := by
  have fold : clear got = (results.map flag).foldl (fun acc b => acc && !b) true := by
    rw [List.foldl_map]
    exact collected
  obtain ⟨sections,info,generated,bit⟩ :=
    DriverRetryCopy.copies place plan clear (results.map flag) run rfl plain fold
  unfold read
  rw [sections,info,generated,bit]
  rfl

#print axioms returned
end DriverRetryPack
