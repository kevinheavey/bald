import LinkReferenceDynamicLink
import LinkReferenceDynamicResolverIO

/-! Check an existing image against a dynamic job. --check demands the
reference's own layout. LinkReferenceCompare and SystemLinkRunMain compare
the files of other linkers. -/
namespace LinkReference.DynamicAudit
open LinkReference.Dynamic DynamicLink

private def unsupported (mode : String) : IO α :=
  throw (IO.userError s!"{mode} does not apply to this kind of dynamic image")

/-- What to examine besides the image itself. -/
structure Request where
  mode : String
  resolvers : Resolver.Execution.Options := {}

private def certify (plan : Plan) (b : ByteArray) : IO Unit := do
  discard <| IO.ofExcept (plan.target.check b)

private def extended (r : Request) (j : Job) (main : Option Nat) (b : ByteArray) : IO Unit := do
  unless r.mode == "--check-resolvers" do
    throw (IO.userError s!"expected -o, --check or --check-resolvers for COPY or indirect functions, not {r.mode}")
  let c ← IO.ofExcept (Copies.audit j main b)
  Resolver.Execution.observe r.resolvers c.group

def run (r : Request) (job : Command.Job) (path : String) : IO Unit := do
  let p ← plan job
  let b ← IO.FS.readBinFile path
  if r.mode == "--check" then return ← certify p b
  match p with
  | .startup _ | .language _ | .consumer .. | .provider _ => unsupported r.mode
  | .plugin j host =>
    unless r.mode == "--check-resolvers" do
      throw (IO.userError "expected -o, --check or --check-resolvers for a plugin")
    let c ← IO.ofExcept (Host.Indirect.audit j b host)
    Resolver.Execution.observe r.resolvers c.group
  | .extended j main => extended r j main b
  | .ordinary j => extended r j none b

end LinkReference.DynamicAudit
