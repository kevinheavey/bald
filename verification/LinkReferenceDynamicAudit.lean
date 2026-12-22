import LinkReferenceDynamicLink
import LinkReferenceDynamicData
import LinkReferenceDynamicProgram
import LinkReferenceDynamicChainRun
import LinkReferenceDynamicPublicationPair
import LinkReferenceDynamicResolverIO
import LinkReferenceDynamicComparePointers
import LinkReferenceDynamicCompareUnwind
import LinkReferenceDynamicTlsCompare
import LinkReferenceDynamicRuntimeHandlers
import LinkReferenceDynamicRuntimeLeaf

/-! Check an existing image against a dynamic job. --check demands the
reference's own layout. The comparisons accept another linker's layout
and match one aspect of its behavior each. -/
namespace LinkReference.DynamicAudit
open LinkReference.Dynamic DynamicLink

private def unsupported (mode : String) : IO α :=
  throw (IO.userError s!"{mode} does not apply to this kind of dynamic image")

private def runtime (mode : String) (b : ByteArray) (x : RuntimeCompare.Subject)
    (alternatives : List ByteArray) : IO Unit := do
  match mode with
  | "--compare-startup" =>
    let p ← IO.ofExcept (RuntimeCompare.pair x b)
    unless alternatives.isEmpty do
      discard <| IO.ofExcept (RuntimeCompare.Application.check p alternatives)
  | "--compare-tls" =>
    if x.job.startup.isSome then discard <| IO.ofExcept (RuntimeCompare.compareTls x b alternatives)
    else
      let c ← IO.ofExcept (RuntimeCompare.Shared.compare x b alternatives)
      if c.block.value.size == 0 && x.imports.isEmpty then
        throw (IO.userError "expected shared TLS storage or an access")
  | "--compare-unwind" => discard <| IO.ofExcept (RuntimeCompare.Unwind.compare x b alternatives)
  | _ => unsupported mode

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
  | "--compare-unwind" => discard <| IO.ofExcept (Compare.Unwind.compare j b libs)
  | "--compare-plt" => discard <| IO.ofExcept (Compare.compareWith j b Compare.observe)
  | "--compare-got" => discard <| IO.ofExcept (Compare.compareWith j b Compare.observeGot)
  | "--compare-data" => discard <| IO.ofExcept (Compare.compareWith j b Compare.observeData)
  | "--compare-pointers" => discard <| IO.ofExcept (Compare.Pointers.compare j b r.against)
  | "--compare-scope" => discard <| IO.ofExcept (Compare.Scope.compare j b r.against)
  | "--compare-exit" => compareExit j b r.against r.status r.limit
  | "--compare-code" => discard <| IO.ofExcept (Compare.Code.compare j b r.against)
  | m => unsupported m

def run (r : Request) (job : Command.Job) (path : String) : IO Unit := do
  let p ← plan job
  let b ← IO.FS.readBinFile path
  let alternatives := r.against.map InputFile.bytes
  if r.mode == "--check" then return ← certify p b
  match p with
  | .startup x =>
    if r.mode == "--compare-publication" && x.plain then extended r x.consumer.job (some x.main) b
    else runtime r.mode b (.of x false) alternatives
  | .language x =>
    unless ["--compare-unwind","--compare-tls"].contains r.mode do unsupported r.mode
    runtime r.mode b (.of x true) alternatives
  | .consumer x labels =>
    unless ["--compare-unwind","--compare-tls"].contains r.mode do unsupported r.mode
    -- Unsized assembly needs the original input section boundaries
    -- supplied to Shared.compare. Both paths check the eager ABI.
    if r.mode == "--compare-tls" && TlsCompare.dedicated x &&
        !x.job.exports.any (fun e => e.kind == 2 && e.size == 0) then
      discard <| IO.ofExcept (TlsCompare.compare x b)
      if alternatives.isEmpty then return ()
    runtime r.mode b (.of ⟨x,0,[],[],[],none,labels,[]⟩ true) alternatives
  | .provider j =>
    unless r.mode == "--compare-tls" do return ← ordinary r j b
    if !alternatives.isEmpty then throw (IO.userError "leaf TLS modules have no dependencies")
    discard <| IO.ofExcept (RuntimeCompare.Leaf.compare j b)
  | .plugin j host =>
    unless r.mode == "--check-resolvers" do
      throw (IO.userError "expected -o, --check or --check-resolvers for a plugin")
    let c ← IO.ofExcept (Host.Indirect.audit j b host)
    Resolver.Execution.observe r.resolvers c.group
  | .extended j main => extended r j main b
  | .ordinary j => if r.mode == "--check-resolvers" then extended r j none b else ordinary r j b

end LinkReference.DynamicAudit
