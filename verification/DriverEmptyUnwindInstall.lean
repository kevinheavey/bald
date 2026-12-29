import DriverEmptyUnwindLayout

/-! An unwind-only installation for DriverProductionRoot.calls. Lookup
uses exactly the arguments available to Calls.unwind. A missing capture
keeps the original call, as does either join in the MIR. -/
namespace LinkReference.Equivalence.DriverEmptyUnwind
open LinkRoutes DriverProductionObserve
open DriverProductionObserve.WriterShortcut

structure Capture (D F S Par I E A : Type) where
  fields : Fields D F S
  serial : Bool
  callbacks : CallsAt Par I E A
  par : Par
  bytes : ByteArray

abbrev Locate (T : Types) (D F S Par I E A : Type) :=
  T.Settings → List T.Object → T.Binding → T.Sections → T.Addresses →
    Option (Capture D F S Par I E A)

variable {T : Types} {D F S Par I E A : Type} {tail : Calls T}
  {locate : Locate T D F S Par I E A} {v : Capture D F S Par I E A}
  {x : T.Settings} {us : List T.Object} {b : T.Binding} {k : T.Classes}
  {live : Nat → Nat → Bool}

def install (tail : Calls T) (locate : Locate T D F S Par I E A) : Calls T :=
  { tail with unwind := fun x us b s a =>
    match locate x us b s a with
    | none => tail.unwind x us b s a
    | some v => scheduled (execute v.fields v.serial v.callbacks v.par v.bytes)
        (fun _ => tail.unwind x us b s a) }

theorem untouched (tail : Calls T) (locate : Locate T D F S Par I E A) :
    (install tail locate).dynamic = tail.dynamic := rfl

/-- Supplies the local call equation of direct and output without a
hypothesis on the original unwind implementation. -/
theorem schedule {s a} (found : locate x us b s a = some v) :
    (install tail locate).unwind x us b s a =
      scheduled (execute v.fields v.serial v.callbacks v.par v.bytes)
        (fun _ => tail.unwind x us b s a) := by
  simp only [install,found]

theorem present {s a} (found : locate x us b s a = some v)
    (outside : v.fields.info ≠ none ∨ v.fields.ifunc_sections ≠ none ∨
      v.fields.interp_phdr ≠ none ∨ v.fields.eh_sec ≠ none) :
    (install tail locate).unwind x us b s a = tail.unwind x us b s a := by
  rw [schedule found,cut _ outside]

/-- No initial jobs record or successful unwind return is needed.
The independent dynamic result, including its full list, passes through. -/
def writers {plan : Layout (install tail locate) x us b k live}
    (found : locate x us b (tail.sections plan.frames) plan.addresses = some v)
    (site : FrameSite plan v.fields) (empty : site.size = 0) (miss : site.referenced = some false)
    (info : v.fields.info = none) (ifunc : v.fields.ifunc_sections = none)
    (interp : v.fields.interp_phdr = none)
    {size : Nat} {one : Content} {two four five : Stores}
    (extent : tail.extent x us b (tail.sections plan.frames) plan.addresses = some size)
    (contents : tail.contents x us b (tail.sections plan.frames) plan.addresses = some one)
    (dynamic : tail.dynamic x us b (tail.sections plan.frames) plan.addresses = some two)
    (tables : tail.tables x us b (tail.sections plan.frames) plan.addresses = some four)
    (headers : tail.headers x us b (tail.sections plan.frames) plan.addresses = some five) :
    { w : Writers (install tail locate) x us b plan.frames plan.addresses //
      w.three = [] ∧ w.two = two } := by
  have ran := write_sections v.fields v.serial v.callbacks v.par v.bytes info ifunc interp
    (site.guard empty miss)
  refine ⟨⟨size,one,two,[],four,five,extent,contents,dynamic,?_,tables,headers⟩,rfl,rfl⟩
  change (install tail locate).unwind x us b (tail.sections plan.frames) plan.addresses = _
  rw [schedule found,ran]
  rfl

#print axioms untouched
#print axioms schedule
#print axioms present
#print axioms writers
end LinkReference.Equivalence.DriverEmptyUnwind
