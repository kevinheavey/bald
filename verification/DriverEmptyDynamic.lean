import DriverWriterShortcutMir
import DriverProductionObserveCalls
import DriverAppliedJobs

/-! Relate write_sections dispatch to the original five logical slots of
DriverProductionObserve.Writers. Neither the table nor its results are
updated here. A worker takes one tick per byte store and one to retire.
Even an omitted callback needs a logical retirement in applyJobs. -/
namespace LinkReference.Equivalence.DriverEmptyDynamic
open LinkRoutes DriverProductionObserve DriverProductionObserve.WriterShortcut
open DriverAppliedJobs DriverJobJoin

structure Capture (D F S Par I E A : Type) where
  fields : Fields D F S
  serial : Bool
  calls : CallsAt Par I E A
  par : Par

variable {D F S Par I E A : Type} {v : Capture D F S Par I E A}

def Capture.run (v : Capture D F S Par I E A) :=
  execute v.fields v.serial v.calls v.par

/-- At the two cuts of DriverWriterShortcutMir, serial_with invokes both
callbacks unconditionally. The right closure of Par::join tests dynamic
first and unwind second (bald-output/src/lib.rs, write_sections).
This is dispatch only, with no claim that either join succeeds. -/
def dispatchArms (m : Fields D F S) : Exit E A → Bool × Bool
  | .returned _ => (false,false)
  | .serialWith => (true,true)
  | .parJoin =>
    if !(m.info.isSome || m.ifunc_sections.isSome || m.interp_phdr.isSome) then
      (false,true)
    else if !m.eh_sec.isSome then (true,false)
    else (true,true)

def scheduled (v : Capture D F S Par I E A) (z : ByteArray) :=
  (v.run z).map fun r => dispatchArms v.fields r.2

/-- No frame premise is needed with multiple workers. In the single
worker case a frame by itself forces the nested serial_with. -/
theorem eligibility (v : Capture D F S Par I E A) (z : ByteArray)
    (info : v.fields.info = none) (iplt : v.fields.ifunc_sections = none)
    (interp : v.fields.interp_phdr = none) :
    scheduled v z = some (v.serial && v.fields.eh_sec.isSome,v.fields.eh_sec.isSome) := by
  cases h : v.fields.eh_sec with
  | none =>
    unfold scheduled Capture.run
    rw [write_sections _ _ _ _ _ info iplt interp h]
    simp [dispatchArms]
  | some id =>
    have cut := otherArm v.fields v.serial v.calls v.par z
      (.inr (.inr (.inr (by rw [h]; simp))))
    change (v.run z).map Prod.snd = _ at cut
    unfold scheduled
    rw [← Function.comp_def (dispatchArms v.fields) Prod.snd, ← Option.map_map,cut]
    cases v.serial <;> simp [dispatchArms,info,iplt,interp]

/-- Counts are independent callback costs, including costs of *potential*
callbacks. No constraint on any of the five costs, even on a shortcut. -/
structure Costs where
  content : Nat
  dynamic : Nat
  unwind : Nat
  tables : Nat
  headers : Nat

def tickets (n : Costs) (arms : Bool × Bool) : List Nat :=
  List.replicate n.content 0 ++ List.replicate (if arms.1 then n.dynamic else 0) 1 ++
  List.replicate (if arms.2 then n.unwind else 0) 2 ++ List.replicate n.tables 3 ++
  List.replicate n.headers 4 ++ [0,1,2,3,4]

variable {T : Types} {c : Calls T} {x : T.Settings} {us : List T.Object}
  {b : T.Binding} {f : T.Shape} {a : T.Addresses}

def queue (w : Writers c x us b f a) : List Stores :=
  [w.one.inputs ++ w.one.notes,w.two,w.three,w.four,w.five]

/-- A schedule for the same jobs. Allow arbitrary interleaving, idle
ticks and even overlapping or out-of-bounds writes. The observed result
is existential, so its bytes cannot justify dropping any work. -/
def Runs (ws : List Stores) (v : Capture D F S Par I E A) (z : ByteArray) : Prop :=
  ∃ arms n, ∃ ts : List (Option Nat), ∃ es out, scheduled v z = some arms ∧
    (ts.filterMap id).Perm (tickets n arms) ∧
    applyJobs ws z ts = some (es,out)

private theorem skipped {ws : List Stores} {z : ByteArray} {i : Nat} {w : Stores}
    (run : Runs ws v z) (slot : ws[i]? = some w) {arms}
    (chosen : scheduled v z = some arms)
    (once : ∀ n, (tickets n arms).count i = 1) : w = [] := by
  obtain ⟨_,n,ts,es,out,eq,perm,ok⟩ := run
  cases Option.some.inj (chosen.symm.trans eq)
  cases w with
  | nil => rfl
  | cons s rest =>
    have short : (ts.filterMap id).count i ≤ (s :: rest).length := by
      rw [perm.count_eq i,once,List.length_cons]
      omega
    rw [insufficient slot short] at ok
    contradiction

theorem staticImage (w : Writers c x us b f a) {z : ByteArray}
    (run : Runs (queue w) v z)
    (info : v.fields.info = none) (iplt : v.fields.ifunc_sections = none)
    (interp : v.fields.interp_phdr = none)
    (mode : v.serial = false ∨ v.fields.eh_sec = none) : w.two = [] := by
  apply skipped run (i := 1) rfl (eligibility v z info iplt interp)
  intro n
  rcases mode with h | h <;> simp [tickets,h,List.count_replicate]

theorem direct (w : Writers c x us b f a) {z : ByteArray}
    (run : Runs (queue w) v z) (info : v.fields.info = none)
    (iplt : v.fields.ifunc_sections = none) (interp : v.fields.interp_phdr = none)
    (eh : v.fields.eh_sec = none) :
    w.two = [] ∧ w.three = [] := by
  refine ⟨staticImage w run info iplt interp (.inr eh),?_⟩
  apply skipped run (i := 2) rfl (eligibility v z info iplt interp)
  intro n
  simp [tickets,eh,List.count_replicate]

#print axioms eligibility
#print axioms staticImage
#print axioms direct
end LinkReference.Equivalence.DriverEmptyDynamic
