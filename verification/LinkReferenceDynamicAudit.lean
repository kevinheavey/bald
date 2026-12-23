import LinkReferenceDynamicLink
import LinkReferenceDynamicProgram
import LinkReferenceDynamicChainRun
import LinkReferenceDynamicPublicationPair
import LinkReferenceDynamicResolverIO
import LinkReferenceDynamicCompareScope

/-! Check an existing image against a dynamic job. --check demands the
reference's own layout. The comparisons accept another linker's layout
and match one aspect of its behavior each. -/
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
  match r.mode with
  | "--check-resolvers" =>
    let c ← IO.ofExcept (Copies.audit j main b)
    Resolver.Execution.observe r.resolvers c.group
  | "--compare-publication" =>
    discard <| IO.ofExcept (Publication.MixedPair.compare j main b r.against r.resolvers.fuel)
  | m => throw (IO.userError
    s!"expected -o, --check, --compare-publication or --check-resolvers for COPY or indirect functions, not {m}")

private def ordinary (r : Request) (j : Job) (b : ByteArray) : IO Unit := do
  let libs := if r.against.isEmpty then j.libraries.map InputFile.ofSource else r.against
  match r.mode with
  | "--compare-publication" => discard <| IO.ofExcept (Publication.Program.check j b libs)
  | "--compare-scope" => discard <| IO.ofExcept (Compare.Scope.compare j b r.against)
  | "--compare-exit" => compareExit j b r.against r.status r.limit
  | "--compare-code" => discard <| IO.ofExcept (Compare.Code.compare j b r.against)
  | m => unsupported m

def run (r : Request) (job : Command.Job) (path : String) : IO Unit := do
  let p ← plan job
  let b ← IO.FS.readBinFile path
  if r.mode == "--check" then return ← certify p b
  match p with
  | .startup x =>
    unless r.mode == "--compare-publication" && x.plain do unsupported r.mode
    extended r x.consumer.job (some x.main) b
  | .language _ | .consumer .. => unsupported r.mode
  | .provider j => ordinary r j b
  | .plugin j host =>
    unless r.mode == "--check-resolvers" do
      throw (IO.userError "expected -o, --check or --check-resolvers for a plugin")
    let c ← IO.ofExcept (Host.Indirect.audit j b host)
    Resolver.Execution.observe r.resolvers c.group
  | .extended j main => extended r j main b
  | .ordinary j => if r.mode == "--check-resolvers" then extended r j none b else ordinary r j b

end LinkReference.DynamicAudit
