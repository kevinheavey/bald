import DriverRouteEvidence
import DriverFreshExits
import LinkEvaluate

namespace LinkReference.Equivalence.DriverFreshExits
open CoreLink (Files Snapshot)
open LinkRoutes LinkSchedule DriverRouteEvidence
open SystemLink.Meaning (Covers)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem selected : driver.select argv = .ok (⟨.bfd,false⟩,argv) := by kernel_rfl

/-- The parsed job supplies both the strip policy and direct paths.
No file lookup affects the interpretation of these literal words. -/
theorem ordinary_guards {fs s j} (fresh : Fresh fs s) (h : HandsFor driver fs argv j) :
    Guards fs s j := by
  obtain ⟨_,_,one,_,_,_,_⟩ := h
  have computes : (fun disk : Files => ((driver.interpret argv : Snapshot _).run disk).toOption.map
      (fun st => (st.job.finish.strip,st.job.inputs.mapM operand))) =
      (fun _ => some (.all,some ["a.o","b.o"])) := by kernel_rfl
  have parsed := congrFun computes fs
  rw [one] at parsed
  exact guards fresh (congrArg Prod.fst (Option.some.inj parsed))
    (congrArg Prod.snd (Option.some.inj parsed))

/-- An escape is outside the local word comparison in DriverPaths.
Distinguish an unclassified input from a retained error word. -/
inductive Exit where
  | repair | selection | bitcode
  deriving DecidableEq

def Exit.reason : Exit → String
  | .repair => "the last output can be repaired"
  | .selection => "the last selection can be repeated"
  | .bitcode => "bitcode"

theorem listed (e : Exit) : e.reason ∈ exits := by cases e <;> decide

inductive Branch where
  | unknown
  | leave (site : Exit)
  | proceed (raw : Bool)
  deriving DecidableEq

def branch (fs : Files) (s : State) (j : Command.Job) (pool : Pool) : Branch :=
  if (repair (loaded fs s) (incremental j (request argv) s.eligible) (s.probes pool)).isSome then
    .leave .repair
  else match inputs fs s j with
    | none => .unknown
    | some us =>
      if originalIR us then .leave .bitcode
      else if retained us s.selectionHit then .leave .selection
      else .proceed (directRaw us)

theorem proceeds {fs s j} (g : Guards fs s j) (pool : Pool) :
    branch fs s j pool = .proceed false := by
  obtain ⟨us,units,ir,raw,hit⟩ := g.units
  simp [branch,g.full,units,ir,hit,raw]

/-- Keep all short-circuit failures. Foreign failures before or between
calls are a separate observation, required absent only on asked links.
For zero archive members prepare_loaded is the only preparation arm. -/
def localPaths (raw : Bool) : Fn → List Path
  | .linkInner => after_ (chain [] [enter .runFull] ++ chain [] [enter .scopeFull] ++
      chain [] [enter .twoStage])
  | .twoStage => after_ (chain [] [(enter .expand).then_,enter .twoStageExpanded])
  | .prepare => after_ (chain [] [(enter (if raw then .raw else .loaded)).then_])
  | .population => chain [] [(enter .select).then_,(can .parse).then_] ++
      chain [] [(enter .selectBeside).then_,(can .parse).then_]
  | _ => []

def early (other : Words) (foreign raw : Bool) (f : Fn) : List Path :=
  match f with
  | .linkInner | .twoStage | .prepare | .population =>
    (localPaths raw f).filter fun w => foreign || !w.events.contains .foreign
  | _ => other f

theorem inside_table (f : Fn) : ∀ w ∈ localPaths false f, w ∈ table f := by
  cases f <;> try exact fun _ h => False.elim (List.not_mem_nil h)
  all_goals decide

theorem accounts {positive : Prop} {other foreign} (h : Accounts positive other)
    (safe : positive → foreign = false) : Accounts positive (early other foreign false) := by
  intro f w mem
  cases f <;> try exact h _ _ mem
  all_goals
    obtain ⟨inside,allowed⟩ := List.mem_filter.mp mem
    constructor
    · exact inside_table _ w inside
    · intro asked
      simpa [safe asked] using allowed

/-- On escape the observation owes no Returns proof. This prevents a
schedule premise from silently assuming the three exclusions. -/
def observed (b : Branch) (l : Layout) (other : Words) (foreign r : Bool)
    (calls : List (Atom Call)) : Prop :=
  match b with
  | .proceed raw => Returns (route (early other foreign raw) (next l)) .link r calls
  | _ => True

theorem drivesFor {i : Between} {c : Calls i.types}
    {mix : Nat → List Stores → ByteArray} {on : Files → List String → Prop} {bald : Linker}
    (domain : ∀ fs args, on fs args → args = argv)
    (observe : ∀ fs, on fs argv → MeantFor driver fs argv →
      ∀ j o, HandsFor driver fs argv j → Covers o = true →
      ∃ s pool, ∃ l : Layout, ∃ other foreign r calls t, Fresh fs s ∧ l.machine = o.machine ∧ Ordinary j l ∧
        Accounts (∃ p, AsksSystemFor driver fs argv p) other ∧
        ((∃ p, AsksSystemFor driver fs argv p) → foreign = false) ∧
        observed (branch fs s j pool) l other foreign r calls ∧
        replay c mix fs argv calls (start c) = some t ∧
        bald fs argv = if r then t.out else none) :
    DrivesFor c driver mix on bald := by
  apply DriverRouteEvidence.drivesFor
  intro fs args here meant j o hand cover
  have eq := domain fs args here
  subst args
  obtain ⟨s,pool,l,other,foreign,r,calls,t,fresh,machine,ordinary,h,safe,run,does,out⟩ :=
    observe fs here meant j o hand cover
  rw [proceeds (ordinary_guards fresh hand)] at run
  exact ⟨l,early other foreign false,r,calls,t,machine,ordinary,accounts h safe,run,does,out⟩

#print axioms ordinary_guards
#print axioms drivesFor
end LinkReference.Equivalence.DriverFreshExits
