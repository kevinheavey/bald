import DriverEmptyDynamic

/-! Realize the schedule contract of DriverEmptyDynamic without any
assumption on the two callback results. Only the synthetic projections
are installed. Use the original calls away from a located invocation. -/
namespace LinkReference.Equivalence.DriverEmptyDynamic
open LinkRoutes DriverProductionObserve DriverAppliedJobs DriverJobJoin

variable {T : Types} {D F S Par I E A : Type}

abbrev Locate (T : Types) (D F S Par I E A : Type) :=
  T.Settings → List T.Object → T.Binding → T.Sections → T.Addresses →
    Option (Capture D F S Par I E A × ByteArray)

/-- The supplied operations describe callback work if actually invoked.
A cut can enable one or both callbacks. Preserve failure on enabled arms. -/
def install (c : Calls T) (locate : Locate T D F S Par I E A) : Calls T :=
  let gate := fun x us b s a (arm : Bool × Bool → Bool) (work : Option Stores) => do
    let some (v,z) := locate x us b s a | work
    let chosen ← scheduled v z
    if arm chosen then work else some []
  {c with
    dynamic := fun x us b s a => gate x us b s a Prod.fst (c.dynamic x us b s a)
    unwind := fun x us b s a => gate x us b s a Prod.snd (c.unwind x us b s a)}

/-- Count the retirements as well as the stores in a completed trace. -/
private theorem ticks (i : Nat) (es : List Event) :
    (es.map Prod.fst).count i = (history i es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j,act⟩ := e
    by_cases same : i = j
    · subst j
      simpa [history] using ih
    · simpa [history,same,Ne.symm same] using ih

variable {c : Calls T} {locate : Locate T D F S Par I E A}
  {x : T.Settings} {us : List T.Object} {b : T.Binding} {f : T.Shape} {a : T.Addresses}
  {v : Capture D F S Par I E A} {z : ByteArray}

/-- The schedule condition holds for every completed interleaving of
the installed jobs, with idle ticks ignored. No content or frame
assumptions, including on the serial join. -/
theorem conforms (w : Writers (install c locate) x us b f a)
    (site : locate x us b (c.sections f) a = some (v,z))
    {ts es out} (ok : applyJobs (queue w) z ts = some (es,out)) :
    ∃ arms n, scheduled v z = some arms ∧ (ts.filterMap id).Perm (tickets n arms) := by
  have dyn := w.dynamic
  have eh := w.unwind
  cases h : scheduled v z with
  | none => simp [install,site,h] at dyn
  | some arms =>
    refine ⟨arms,⟨(w.one.inputs ++ w.one.notes).length,w.two.length,w.three.length,
      w.four.length,w.five.length⟩,rfl,?_⟩
    have d : (if arms.1 then w.two.length else 0) = w.two.length := by
      cases ha : arms.1
      · simp [install,site,h,ha] at dyn
        simp [dyn]
      · rfl
    have u : (if arms.2 then w.three.length else 0) = w.three.length := by
      cases ha : arms.2
      · simp [install,site,h,ha] at eh
        simp [eh]
      · rfl
    obtain ⟨done,_,ids⟩ := barrier ok
    rw [← ids,List.perm_iff_count]
    intro i
    rw [ticks,history_eq done]
    simp only [tickets,d,u]
    match i with
    | 0 | 1 | 2 | 3 | 4 | _+5 =>
      simp [jobs,queue,List.count_replicate] <;> omega

theorem runs (w : Writers (install c locate) x us b f a)
    (site : locate x us b (c.sections f) a = some (v,z)) :
    Runs (queue w) v z := by
  obtain ⟨ts,es,out,ok⟩ := available (queue w) z
  obtain ⟨arms,n,h,perm⟩ := conforms w site ok
  exact ⟨arms,n,ts,es,out,h,perm,ok⟩

theorem installed (w : Writers (install c locate) x us b f a)
    (site : locate x us b (c.sections f) a = some (v,z))
    (info : v.fields.info = none) (iplt : v.fields.ifunc_sections = none)
    (interp : v.fields.interp_phdr = none)
    (mode : v.serial = false ∨ v.fields.eh_sec = none) : w.two = [] :=
  staticImage w (runs w site) info iplt interp mode

#print axioms conforms
#print axioms runs
#print axioms installed
end LinkReference.Equivalence.DriverEmptyDynamic
