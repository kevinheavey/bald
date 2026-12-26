import DriverGraph
import DriverRouteEvidenceSites

/-! The actual labelling used in DriverPaths.loops. Decoding is a pure
function. These theorems check it on the indicated labels, not that the
labels describe the path of some execution of the binary. -/
namespace DriverRouteEvidenceMir
open DriverGraph LinkRoutes LinkReference.Equivalence.DriverRouteEvidence

def head := "::extend_far_targets<"

def leaveSite (s : ComputeExit.Site) : Site Fn where
  callee := ComputeExit.callee s
  labels := [.leave (ComputeExit.reason s)]
  follows := ComputeExit.follows s

def initial (r : Ready) : Site Fn where
  callee := "bald_layout::compute_impl<"
  labels := [.event (.enter (.once r) none)]
  results := [("",.inr (.once r))]
  avoids := some head

def spec (paths : List (Fn × String)) (r : Ready) : Spec Fn where
  paths := paths
  closing := [.event (did .settled)]
  sites := [initial r,
    { callee := "bald_layout::compute_impl<", labels := [.event (did .again),.event (.enter (.once .nothing) none)],
      results := [("",.inr (.once .nothing))], follows := some head, avoids := some "bald_layout::plan_tocs<" },
    leaveSite .tocs, leaveSite .branch, leaveSite .discarded]

theorem leaves (s : ComputeExit.Site) : left (leaveSite s).labels = [ComputeExit.reason s] ∧
    ComputeExit.reason s ∈ exits := ⟨by rfl,ComputeExit.listed s⟩

/-- At the loop head compute_impl has succeeded. Its error path instead
returns early. A final Ok emits the closing label, an Err does not. -/
def decode (paths : List (Fn × String)) (r : Ready) (success : Bool) : List Path :=
  let s := spec paths r
  let begin_ := (initial r).labels
  let before := begin_ ++ [.sees (.inr (.once r)) true]
  let early := begin_ ++ [.sees (.inr (.once r)) false,.err]
  let last := if success then s.closing ++ [.ok] else [.err]
  (loopWords s .farRound ([before],[early],[],[last],[])).1

theorem decoded (paths : List (Fn × String)) (r : Ready) :
    decode paths r true = compute r .settled ∧ decode paths r false = compute r .foreign := by
  cases r <;> exact ⟨rfl,rfl⟩

#print axioms decoded
end DriverRouteEvidenceMir
