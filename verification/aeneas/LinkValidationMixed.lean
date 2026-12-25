import LinkValidationPlan
import LinkValidationGapAssembly

/-! No restriction on which comparison branch the Rust section
constructor takes. The validator sorts nonempty reservations only.
The committed operations retain their enumeration and copy order.
As in LinkValidationPlan, `validate` is a model written by hand that is
not checked against the compiled validator. -/
namespace LinkPatch.Validation.Combined
open Aeneas Aeneas.Std Result Admission Relr Relr.Store Relr.Elf Partition

def projection : Option Unit := do
  Validation.projection

theorem decoded : projection = some () := by
  rw [projection,Validation.decoded]

def validate (graph : Option Unit) (size : Nat) (groups : List (List Input))
    (sort : List Copy → List Copy) : Result (Option (List Mixed.Operation)) :=
  match graph with
  | none => fail .panic
  | some () => do
    let candidates ← list size groups.flatten
    ok (candidates.bind fun ops => (finishPlan sort (Mixed.sections ops)).map (fun _ => ops))

def run := validate projection

def operations (old : ByteArray) (groups : List (List Input)) :=
  Mixed.program (bytes old) (groups.flatten.map Input.body)

variable {old : ByteArray} {before now : List ByteArray} {hashed : Bool}
    {p : Predict.Prediction} {host : old.size ≤ Std.Usize.max}
    {is : List Input} {groups : List (List Input)}

theorem planned (made : Predict.predict old before now hashed = .ok p)
    (encoded : Encodes (Field.buffer old host) p.edits is)
    (enumerated : groups.flatten.Perm is) :
    let ops := operations old groups
    ops.Perm (Mixed.forecast old p) ∧ Parallel.prepare old.size (Mixed.sections ops) ∧
    ByteStore.batch old (Mixed.writes ops) = some p.out ∧
    ∀ sort, Ordered (sort (Mixed.sections ops)) (Mixed.sections ops) →
      run old.size groups sort = ok (some ops) := by
  have perm := enumerated.map Input.body
  rw [encoded.2] at perm
  have same : (operations old groups).Perm (Mixed.forecast old p) :=
    perm.filterMap (Mixed.issue (bytes old))
  have args : Inputs (Field.buffer old host) groups.flatten :=
    fun i mem => encoded.1 i (enumerated.mem_iff.mp mem)
  obtain ⟨safe,_,_,serial,_⟩ := Mixed.scheduled made same
  refine ⟨same,safe,serial,?_⟩
  intro sort order
  have pass := (accepted order).mpr ⟨(Parallel.checked safe).2,rfl⟩
  unfold run
  rw [decoded]
  simp only [validate,assembled args,bind_ok,Option.bind_some]
  change ok ((finishPlan sort (Mixed.sections (operations old groups))).map (fun _ => operations old groups)) = _
  rw [pass]
  rfl

end LinkPatch.Validation.Combined
#print axioms LinkPatch.Validation.Combined.planned
