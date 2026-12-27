import DriverDriveSitesLocal

/-! Semantics of the checked call sites. A batch G includes the selected
argument view, raw units and positions. P observes the prepared payload
modulo the two overwritten fields: finish consumes it with [] and None.
The same driver, timer and transaction are implicit throughout. The
ByteArray observes finish's output on Ok(()), not publication. Cancellation
here records reaching the live Option's conditional drop, not whether the
option held a worker, nor whether stop/join/abandon succeeded. -/
namespace LinkReference.Equivalence.DriverDriveSites
open Aeneas.Control Control_bald_elf_driver

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def certified : Bool :=
  fullRows fn_full data_fn_full && fullExpandedRows fn_fullExpanded data_fn_fullExpanded &&
  expandedRows fn_expanded data_fn_expanded && expandedRunRows fn_expandedRun data_fn_expandedRun &&
  startRows fn_start data_fn_start && scriptsRows fn_scripts data_fn_scripts &&
  impliedRows fn_implied data_fn_implied && mapErrorRows fn_mapError data_fn_mapError &&
  locateRows fn_locate data_fn_locate && dropSite

theorem certified_ok : certified = true := by
  unfold certified
  rw [fullOperands,fullExpandedOperands,expandedOperands,expandedRunOperands,
      startOperands,scriptsOperands,impliedOperands,mapErrorOperands,locateOperands,dropChecked]
  rfl

abbrev Answer (ε : Type) := Except ε ByteArray

inductive Reg (ε G P : Type) where
  | init
  | ready
  | batch (g : G)
  | prepared (p : P)
  | err (e : ε)
  | finished (a : Answer ε)
  | returned (a : Answer ε)
  | dropped (e : ε)

variable {ε G P : Type}
open Reg

def test : Reg ε G P → Option Bool
  | .err _ => some false
  | .ready | .batch _ | .prepared _ => some true
  | _ => none

def capture {A : Type} (put : A → Reg ε G P) : Except ε A → Reg ε G P
  | .ok a => put a
  | .error e => err e

/-- Only call outcomes at the leaves. setup erases the prepopulation
handle; implicit observes Ok(None) as Ok(()) on this script-free slice.
member retains any changes to the raw vector. -/
structure Leaves (ε G P : Type) where
  setup : Except ε Unit
  inputs : Except ε G
  implicitArgs : G → Except ε Unit
  member : G → Except ε G
  prepare : G → Except ε P
  write : P → Answer ε
  quotes : ε → Bool
  context : ε → ε

def step (l : Leaves ε G P) (next : G → Option (Reg ε G P)) :
    Op → Reg ε G P → Option (Reg ε G P)
  | .warm, .init => (localRun start .warm () l.setup).map (capture fun _ => ready)
  | .expand, .ready => some (capture batch l.inputs)
  | .scripts, .batch g =>
      (localRun noScript .scripts () (l.implicitArgs g)).map (capture fun _ => batch g)
  | .implied, .batch g => (localRun nonRel .implied g (l.member g)).map (capture batch)
  | .enter, .batch g | .forward, .batch g | .invoke, .batch g => next g
  | .load, .batch g => some (capture prepared (l.prepare g))
  | .finish, .prepared p => some (finished (l.write p))
  | .mapError, .finished (.ok b) => some (returned (.ok b))
  | .mapError, .finished (.error e) =>
      (mapped l.quotes l.context e).map fun x => returned (.error x)
  | .residual, .err e => some (returned (.error e))
  | .cleanup, .returned (.error e) => some (dropped e)
  | _, _ => none

def exec (l : Leaves ε G P) (code : Flow Op)
    (next : G → Option (Reg ε G P)) (s : Reg ε G P) :=
  if certified then code.execute (step l next) test s else none

def callExpanded (l : Leaves ε G P) (g : G) :=
  exec l expanded (fun x => exec l (runBody fn_expandedRun) (fun _ => none) (batch x)) (batch g)

def callFull (l : Leaves ε G P) :=
  exec l (full fn_full) (fun g => exec l handoff (callExpanded l) (batch g)) init

def result : Reg ε G P → Option (Answer ε)
  | .dropped e => some (.error e)
  | .returned a => some a
  | _ => none

def tagged (l : Leaves ε G P) : Answer ε → Answer ε
  | .error e => .error (if l.quotes e then l.context e else e)
  | .ok b => .ok b

theorem expandedResult (l : Leaves ε G P) (g : G) :
    callExpanded l g = some (returned ((l.prepare g).bind fun p => tagged l (l.write p))) := by
  unfold callExpanded exec
  rw [certified_ok,serial,inner]
  cases h : l.prepare g with
  | error e => simp [Flow.execute,step,h,capture,test,Except.bind]
  | ok p =>
    cases hw : l.write p <;>
      simp [Flow.execute,step,h,hw,capture,test,Except.bind,mappedReturn,tagged]

theorem fullResult (l : Leaves ε G P) :
    callFull l =
      match l.setup with
      | .error e => some (returned (.error e))
      | .ok _ => match l.inputs with
        | .error e => some (dropped e)
        | .ok g => match l.implicitArgs g with
          | .error e => some (dropped e)
          | .ok _ => match l.member g with
            | .error e => some (dropped e)
            | .ok u => callExpanded l u := by
  unfold callFull exec
  rw [certified_ok,outer,passAlong]
  cases a : l.setup with
  | error => simp [Flow.execute,step,startReturn,a,capture,test]
  | ok =>
    cases b : l.inputs with
    | error => simp [Flow.execute,step,startReturn,a,b,capture,test,failed]
    | ok g =>
      cases c : l.implicitArgs g with
      | error => simp [Flow.execute,step,startReturn,scriptsReturn,a,b,c,capture,test,failed]
      | ok =>
        cases d : l.member g <;>
          simp [Flow.execute,step,startReturn,scriptsReturn,memberReturn,a,b,c,d,capture,test,failed]

#print axioms certified_ok
#print axioms expandedResult
#print axioms fullResult
end LinkReference.Equivalence.DriverDriveSites
