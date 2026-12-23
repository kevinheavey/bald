import LinkReferenceDynamicLink
import LinkReferenceDynamicChainRun
import LinkReferenceDynamicResolverIO
import LinkReferenceDynamicCompareScope

/-! Check an existing image against a dynamic job. --check demands the
reference's own layout. --compare-exit runs another linker's program and
libraries in the model as well. LinkReferenceCompare compares everything else. -/
namespace LinkReference.DynamicAudit
open LinkReference.Dynamic DynamicLink

private def unsupported (mode : String) : IO α :=
  throw (IO.userError s!"{mode} does not apply to this kind of dynamic image")

private def compareExit (j : Job) (other : ByteArray) (libs : List InputFile)
    (status : Nat) (limit : Option Nat) : IO Unit := do
  let pair ← IO.ofExcept (Compare.Scope.compare j other libs)
  let mut attempt := 0
  repeat
    let fuel := limit.getD (Compare.Chain.budget attempt)
    match Compare.Chain.certify pair status fuel with
    | .ok _ => break
    | .error e =>
      if limit.isSome || e != Compare.Chain.exhausted then throw (IO.userError e)
      attempt := attempt+1

/-- What to examine besides the image itself. -/
structure Request where
  mode : String
  against : List InputFile := []
  resolvers : Resolver.Execution.Options := {}
  status : Nat := 0
  limit : Option Nat := none

private def certify (plan : Plan) (b : ByteArray) : IO Unit := do
  discard <| IO.ofExcept (plan.target.check b)

private def extended (r : Request) (j : Job) (main : Option Nat) (b : ByteArray) : IO Unit := do
  unless r.mode == "--check-resolvers" do
    throw (IO.userError s!"expected -o, --check or --check-resolvers for COPY or indirect functions, not {r.mode}")
  let c ← IO.ofExcept (Copies.audit j main b)
  Resolver.Execution.observe r.resolvers c.group

private def ordinary (r : Request) (j : Job) (b : ByteArray) : IO Unit := do
  unless r.mode == "--compare-exit" do unsupported r.mode
  compareExit j b r.against r.status r.limit

def run (r : Request) (job : Command.Job) (path : String) : IO Unit := do
  let p ← plan job
  let b ← IO.FS.readBinFile path
  if r.mode == "--check" then return ← certify p b
  match p with
  | .startup _ | .language _ | .consumer .. => unsupported r.mode
  | .provider j => ordinary r j b
  | .plugin j host =>
    unless r.mode == "--check-resolvers" do
      throw (IO.userError "expected -o, --check or --check-resolvers for a plugin")
    let c ← IO.ofExcept (Host.Indirect.audit j b host)
    Resolver.Execution.observe r.resolvers c.group
  | .extended j main => extended r j main b
  | .ordinary j => if r.mode == "--check-resolvers" then extended r j none b else ordinary r j b

end LinkReference.DynamicAudit
