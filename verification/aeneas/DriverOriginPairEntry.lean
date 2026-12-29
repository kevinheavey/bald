import DriverOriginPair
import DriverScopeDisk
import DriverReadJoinControls

/-! At Entry the caller exposes a projection of successful expansion,
not a group or any fields of a parsed file. Setup and load are separate
cuts. In particular nothing here equates the post-load ranks with the
pre-load ranks. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace LinkReference.Equivalence.DriverOriginPair
open DriverProductionRoot DriverReadRanks DriverGnuDomain
open DriverProductionObserve (Native Entry paths)
open DriverScopeDisk (Reads first original)
open DriverUnifiedScope (InputKind)
open DirectInputOrder (Index)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {τ ρ : Type} [bald_output_apply_types.Foreign τ] [bald_input_rank.Foreign ρ]
  {c : Context Sample.World τ} {disk : CoreLink.Files} {p q : String}
  {xs : Groups.InputsOf ρ} {strip : Bool} {a b : ByteArray} {u v : BaldStage.Parsed τ}
  {keys : bald_input_name.NameHashKeys} {settings : LinkReference.Command.State → BaldStage.Settings}
  {i : BaldStage.Inner} {tail : LinkRoutes.Calls (i.types τ)}
  {ε G P R D L : Type} {r : Native (i.types τ) ε G P R D L}

/-- Even on an error from finish, the actual expanded group's raw
list is fixed by the worker calls. No independent Intake.raw equality
or successful expand equation is needed. -/
theorem enter (made : Pair settings i tail c disk strip p q xs a b u v keys)
    (view : G → Inputs (BaldStage.Parsed τ)) (time : Index [p,q] → Time)
    (run : r.run disk (argv strip [p,q]) = (r.expand disk (argv strip [p,q])).bind r.expanded)
    (project : (r.expand disk (argv strip [p,q])).toOption.map (fun g => (r.settings g,view g)) =
      (workers c disk xs time).map (settings (DriverStripParity.state strip [p,q]),·))
    (next : ∀ g, r.expand disk (argv strip [p,q]) = .ok g →
      r.expanded g = (r.load g).bind r.finish)
    (load : ∀ g, r.expand disk (argv strip [p,q]) = .ok g → ∃ pop, r.load g = .ok pop) :
    ∃ g pop, Entry r disk (argv strip [p,q]) g pop ∧ view g = raw p q a b u v ∧
      r.settings g = settings (DriverStripParity.state strip [p,q]) ∧
      DriverReadJoin.command settings inv disk (argv strip [p,q]) = some (r.settings g,[p,q]) ∧
      expand (Bald.front i (DriverReadJoin.source (reader c ranks) (DriverReadJoin.command settings)))
        disk (r.settings g) [p,q] = some (view g) ∧
      r.run disk (argv strip [p,q]) = r.finish pop := by
  rw [made.calls time] at project
  cases opened : r.expand disk (argv strip [p,q]) with
  | error e => rw [opened] at project; cases project
  | ok g =>
    rw [opened] at project
    obtain ⟨pop,loaded⟩ := load g opened
    have entry : Entry r disk (argv strip [p,q]) g pop := ⟨run,opened,next g opened,loaded⟩
    have eq : (r.settings g,view g) =
        (settings (DriverStripParity.state strip [p,q]),raw p q a b u v) := Option.some.inj project
    obtain ⟨sx,rows⟩ := Prod.mk.inj eq
    exact ⟨g,pop,entry,rows,sx,by rw [sx]; exact DriverReadJoin.interpreted settings made.domain,
      by rw [sx,rows]; exact made.ordered.batch.run,entry.result⟩

/-- Transfer eligibility from the representative by the two reads alone. -/
theorem ready {k : InputKind} (h : Reads disk k) : DriverReadJoin.Ready disk paths := by
  intro n hn
  obtain ⟨d,f,read,ok⟩ := DriverReadJoin.ready k n hn
  refine ⟨d,f,Eq.trans ?_ read,ok⟩
  match n with
  | 0 => exact h.readA.trans (original k).readA.symm
  | 1 => exact h.readB.trans (original k).readB.symm
  | n+2 => simp [paths] at hn

theorem scope (settings : LinkReference.Command.State → BaldStage.Settings)
    (i : BaldStage.Inner) (tail : LinkRoutes.Calls (i.types τ))
    (c : Context Sample.World τ) (wide : System.Platform.numBits = 64)
    (gnu : c.storage.parse.lld.1 = false) {k : InputKind} (h : Reads disk k)
    (args : List.Forall₂ Direct xs.val paths) :
    ∃ u v keys, Pair settings i tail c disk true "a.o" "b.o" xs (first k) LinkShared.second u v keys :=
  pair settings i tail c wide gnu h.domain (ready h) args h.readA h.readB

/-- The Entry, cmd and opened fields used by DriverScopeJoin.Execution,
all on the same disk. The remaining files field relates this raw pair
to the loaded population and is deliberately outside the eager cut. -/
theorem scopedEntry (settings : LinkReference.Command.State → BaldStage.Settings)
    (tail : LinkRoutes.Calls (i.types τ))
    (wide : System.Platform.numBits = 64) (gnu : c.storage.parse.lld.1 = false)
    {k : InputKind} (h : Reads disk k) (args : List.Forall₂ Direct xs.val paths)
    (view : G → Inputs (BaldStage.Parsed τ)) (time : Index paths → Time)
    (run : r.run disk (argv true paths) = (r.expand disk (argv true paths)).bind r.expanded)
    (project : (r.expand disk (argv true paths)).toOption.map (fun g => (r.settings g,view g)) =
      (workers c disk xs time).map (settings (DriverStripParity.state true paths),·))
    (next : ∀ g, r.expand disk (argv true paths) = .ok g →
      r.expanded g = (r.load g).bind r.finish)
    (load : ∀ g, r.expand disk (argv true paths) = .ok g → ∃ pop, r.load g = .ok pop) :
    let front := Bald.front i (DriverReadJoin.source (reader c ranks) (DriverReadJoin.command settings))
    ∃ g pop u v keys, Entry r disk (argv true paths) g pop ∧
      front.command disk (argv true paths) = some (r.settings g,paths) ∧
      expand front disk (r.settings g) paths = some (view g) ∧
      view g = raw "a.o" "b.o" (first k) LinkShared.second u v ∧
      Pair settings i tail c disk true "a.o" "b.o" xs (first k) LinkShared.second u v keys := by
  obtain ⟨u,v,keys,made⟩ := scope settings i tail c wide gnu h args
  obtain ⟨g,pop,entry,rows,_,cmd,opened,_⟩ := enter (r := r) made view time run project next load
  exact ⟨g,pop,u,v,keys,entry,cmd,opened,rows,made⟩

#print axioms scopedEntry
#print axioms enter
#print axioms ready
#print axioms scope
end LinkReference.Equivalence.DriverOriginPair
