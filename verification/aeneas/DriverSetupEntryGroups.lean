import DriverSetupEntry
import DriverSetupEntryRows
import DriverPollFresh

/-! Script accumulation between open_groups and apply_expanded_scripts.
This projection stops on format events, a non-File argument, a non-One
group or a nonzero shift. Both GroupEnds.assign and deduplicate take
mutable slices of scripts, so neither can grow the initially empty vector.
The values of the units after deduplication are still worker observations. -/
namespace LinkReference.Equivalence.DriverSetupEntry
open CoreLink (Files)
open DriverRouteEvidence.Witness (j1 src)
open DriverProductionObserve (Native Entry)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads)
open DriverUnifiedScope (InputKind)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- At the registry and place calls, retain the group constructor and
the result of Renumber.place. Unsupported constructors never stand for
an empty contribution. -/
inductive Group (U : Type) where
  | one (unit : U) (shift : Option UInt32)
  | many
  | script

variable {U : Type}

def push (acc : List U × List Unit) (group : Group U) :
    Option (List U × List Unit) := do
  let .one unit (some 0) := group | none
  guard pushRows
  return (acc.1 ++ [unit],acc.2)

def collect (files : List Bool) (formats : List Unit) (groups : List (Group U)) :
    Option (List U × List Unit) := do
  guard (files.length == groups.length && files.all id && formats.isEmpty)
  guard (groups.all (fun | .one .. => true | _ => false) && registryRows)
  let result ← groups.foldlM push ([],[])
  guard finishRows
  return result

theorem direct (xs : List U) :
    collect (List.replicate xs.length true) [] (xs.map fun x => .one x (some 0)) =
      some (xs,[]) := by
  have all : (xs.map fun x => Group.one x (some 0)).all
      (fun | .one .. => true | _ => false) = true := by simp
  have placed (ys : List U) (acc : List U × List Unit) :
      (ys.map fun x => Group.one x (some 0)).foldlM push acc =
        some (acc.1 ++ ys,acc.2) := by
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp [List.foldlM_cons,push,pushOK,guard,ih]
  simp [collect,all,registryOK,finishOK,guard,placed]

/-- Information supplied before the expansion. The fallback view is used
unchanged outside the supported cases. In particular the projection
cannot silently clear a script on an unrecognized worker result. -/
structure Batch (U : Type) where
  files : List Bool
  formats : List Unit
  groups : List (Group U)

variable {T : LinkRoutes.Types} {ε G P R D L C E H X Stage : Type}
  {fs : Files} {k : InputKind} {g : G} {pop : P}

def observed (v : G → View C E U H X) (batch : G → Batch U) (g : G) :=
  let b := batch g
  match collect b.files b.formats b.groups with
  | none => v g
  | some (_,scripts) => {v g with scripts}

variable (v : G → View C E U H X) (batch : G → Batch U)

/-- Relate command fields and the two post-debug worker constructors to
the concrete GNU command and the two eager probes. This relation contains
no observation of the final scripts vector or either Aux result. -/
structure Projects (fs : Files) (g : G) (st : DriverFreshExits.State) : Prop where
  command : LinkEvaluate.go j1.read fs = .ok (src,none) →
    (v g).cliOrder = none ∧ (v g).sections = none ∧
    (batch g).files = [true,true] ∧ (batch g).formats = []
  workers : DriverFreshExits.inputs fs st j1 = some [.object 0 false,.object 0 false] →
    ∃ a b, (batch g).groups = [.one a (some 0),.one b (some 0)]

theorem fresh (read : Reads fs k) (st : DriverFreshExits.State) (seen : Projects v batch fs g st) :
    DriverDriveImplicit.Fresh (observed v batch g) := by
  have scope : DriverScopeDisk.Scope fs argv := ⟨rfl,k,read⟩
  obtain ⟨order,sections,files,formats⟩ := seen.command read.front.source
  obtain ⟨a,b,groups⟩ := seen.workers (DriverPollFresh.command scope st).2.2.2
  have pair : collect [true,true] [] [.one a (some 0),.one b (some 0)] =
      some ([a,b],[]) := direct [a,b]
  simp only [observed,files,formats,groups,pair]
  exact ⟨rfl,order,sections⟩

theorem reached (io : DriverDriveSetup.Output ε H X Stage) (tx : X) (estimate : Option UInt64)
    (s : DriverDriveSites.Aux ε G) (root : Option String) (other : String → String)
    (display : ε → String) (r : Native T ε G P R D L)
    (read : Reads fs k) (missing : fs.read "out" = none)
    (opened : r.expand fs argv = .ok g) (st : DriverFreshExits.State)
    (seen : Projects v batch fs g st) (member : s.member g = .ok g)
    (loaded : r.load g = .ok pop) :
    let u := caller io tx estimate s (observed v batch) root other display r
    Entry {r with run := u.run, expanded := u.expanded fs} fs argv g pop :=
  entry io tx estimate s _ root other display r read missing opened
    (fresh v batch read st seen) member loaded

#print axioms direct
#print axioms fresh
#print axioms reached
end LinkReference.Equivalence.DriverSetupEntry
