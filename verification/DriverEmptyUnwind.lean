import DriverWriterShortcutMir
import DriverProductionObserveCalls
import DriverJobJoin

/-! Unwind stores on the direct write_sections path. Keep the caller's
table, including its dynamic job. A job index is permanent even when the
corresponding callback never ran. -/
namespace LinkReference.Equivalence.DriverEmptyUnwind
open LinkRoutes DriverJobJoin DriverProductionObserve
open DriverProductionObserve.WriterShortcut

variable {D F S Par I E A : Type} {m : Fields D F S} {serial : Bool}
  {callbacks : CallsAt Par I E A} {par : Par} {z : ByteArray}
  {T : Types} {c : Calls T} {x : T.Settings} {us : List T.Object} {b : T.Binding}
  {f : T.Shape} {a : T.Addresses}

/-- Only bb16 and bb17 can hand off to eh_side. A cut permits stores
but makes no promise about their presence, values or success. -/
def dispatch : Block → Bool
  | .serialWith | .parJoin => true
  | _ => false

/-- Operation provenance at the barrier. An unwind store must arise
from a dispatch in this invocation. Other job indices are unrestricted.
This is a contract on instrumentation, independent of the table results. -/
def Issued (run : Option (List Block × Exit E A)) (es : List Event) : Prop :=
  ∀ w, (2,some w) ∈ es → ∃ trace exit, run = some (trace,exit) ∧ trace.any dispatch = true

def queue (w : Writers c x us b f a) :=
  jobs [w.one.inputs ++ w.one.notes,w.two,w.three,w.four,w.five]

/-- Invert the barrier before looking at bytes. The single return token
is required even for a skipped job. -/
theorem operations {es : List Event} (w : Writers c x us b f a)
    (join : joined (queue w) es = true) :
    w.three = [] ↔ ∀ store, (2,some store) ∉ es := by
  have hist := completion join (i := 2) (w := w.three) rfl
  have hits (s : Nat × UInt8) : (2,some s) ∈ es ↔ s ∈ w.three := by
    have iff : some s ∈ history 2 es ↔ s ∈ w.three := by simp [hist]
    rw [← iff,history,List.mem_filterMap]
    constructor
    · exact fun h => ⟨(2,some s),h,rfl⟩
    · rintro ⟨⟨i,t⟩,mem,eq⟩
      by_cases h : 2 = i
      · subst i
        cases Option.some.inj eq
        exact mem
      · simp [h] at eq
  simp only [hits]
  exact ⟨fun h => by simp [h],fun h => List.eq_nil_iff_forall_not_mem.mpr h⟩

theorem noFrames {es : List Event} (w : Writers c x us b f a)
    (join : joined (queue w) es = true) (issued : Issued (execute m serial callbacks par z) es)
    (info : m.info = none) (ifunc : m.ifunc_sections = none)
    (interp : m.interp_phdr = none) (eh : m.eh_sec = none) : w.three = [] := by
  apply (operations w join).mpr
  intro s mem
  obtain ⟨trace,exit,ran,hit⟩ := issued s mem
  cases Option.some.inj ((write_sections m serial callbacks par z info ifunc interp eh).symm.trans ran)
  exact Bool.noConfusion hit

/-- Project the unwind component of a block log. A cut needs its
own observation. In particular a missing result at a join is not a
successful empty writer. -/
def scheduled (run : Option (List Block × Exit E A)) (observe : Block → Option Stores) :
    Option Stores := do
  let (trace,_) ← run
  return (← (trace.filter dispatch).mapM observe).flatten

/-- At either actual join we need the observed job, even if an empty
payload would have exactly the same effect on the file. -/
theorem cut (observe : Block → Option Stores)
    (present : m.info ≠ none ∨ m.ifunc_sections ≠ none ∨
      m.interp_phdr ≠ none ∨ m.eh_sec ≠ none) :
    scheduled (execute m serial callbacks par z) observe =
      observe (if serial then .serialWith else .parJoin) := by
  let job := if serial then Block.serialWith else Block.parJoin
  have path : (execute m serial callbacks par z).map (fun r => r.1.filter dispatch) =
      some [job] := by
    unfold job
    rcases m with ⟨_|d, _|g, _|i, _|h⟩ <;> cases serial <;>
      first | rfl | simp at present
  obtain ⟨⟨trace,exit⟩,run,only⟩ := Option.map_eq_some_iff.mp path
  change trace.filter dispatch = [job] at only
  rw [run]
  change scheduled _ observe = observe job
  simp [scheduled,only,List.mapM_cons,List.mapM_nil]
  cases observe job <;> simp

/-- The local schedule equation suffices for provenance in every
accepted interleaving. No byte-image equivalence or job separation. -/
theorem issuedOfSchedule {es : List Event} (w : Writers c x us b f a)
    (join : joined (queue w) es = true) {run : Option (List Block × Exit E A)}
    {observe : Block → Option Stores}
    (atCall : c.unwind x us b (c.sections f) a = scheduled run observe) :
    Issued run es := by
  intro s mem
  have nonempty : w.three ≠ [] := fun h => (operations w join).mp h s mem
  have eq := atCall.symm.trans w.unwind
  obtain _ | ⟨trace,exit⟩ := run
  · cases eq
  refine ⟨trace,exit,rfl,?_⟩
  cases test : trace.any dispatch with
  | true => rfl
  | false =>
    have empty : trace.filter dispatch = [] := by
      exact List.filter_eq_nil_iff.mpr (List.any_eq_false.mp test)
    simp [scheduled,empty] at eq
    exact False.elim (nonempty eq)

#print axioms cut
#print axioms issuedOfSchedule
#print axioms operations
#print axioms noFrames
end LinkReference.Equivalence.DriverEmptyUnwind
