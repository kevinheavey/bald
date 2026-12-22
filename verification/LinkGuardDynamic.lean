import LinkHistoryTls

/-! A checked dynamic publisher. At a given edit both linkers see the
same *current* libraries, including sparse recoveries at other paths.
The independent two-tree comparison remains a separate experiment. -/
namespace LinkGuardDynamic
open LinkDelta.Dynamic LinkReference.Dynamic
open LinkHistoryDynamic (Role)
open LinkObjects.Observed (Kind Plan Produced)

inductive Command where
  | ordinary (request : Request) (role : Role)
  | tls (request : Request) (role : Role) (system : List String)

def Command.edit : Command → Edit
  | .ordinary r _ => r.edit
  | .tls r role system => ⟨r.dst,LinkHistoryTls.target r role system⟩

structure Proposal where
  command : Command
  kind : Kind
  plan : Plan

def Proposal.dst (e : Proposal) := e.command.edit.dst

/-- Check the actual scope, settings and role, or the TLS provider
and consumer evidence. The reference is indexed by its own bytes. -/
inductive View (fs : Files) (b : ByteArray) : Command → ByteArray → Type where
  | ordinary {r : Request} {role j libs} (ready : r.job fs = .ok j)
      (used : r.select fs = .ok libs)
      (ok : LinkHistoryDynamic.Agreement j b (libs.direct ++ libs.runtime) role) :
      View fs b (.ordinary r role) ok.reference
  | tls {r role system t ref}
      (ready : LinkHistoryTls.target r role system fs = .ok t)
      (linked : t.fresh = .ok ref)
      (ok : LinkHistoryTls.Agreement b ref t t) :
      View fs b (.tls r role system) ref

def inspect (fs : Files) (b : ByteArray) :
    (c : Command) → Except String (Σ ref, View fs b c ref)
  | .ordinary r role => do
    match ready : r.job fs, used : r.select fs with
    | .error err,_ | _,.error err => throw err
    | .ok j,.ok libs =>
      let a ← LinkHistoryDynamic.compare j b (libs.direct ++ libs.runtime) role
      return ⟨a.reference,.ordinary ready used a⟩
  | .tls r role system => do
    match ready : LinkHistoryTls.target r role system fs with
    | .error err => throw err
    | .ok t =>
      match linked : t.fresh with
      | .error err => throw err
      | .ok ref =>
        let a ← LinkHistoryTls.agree b ref t t linked
        return ⟨ref,.tls ready linked a⟩

def attempt (fs : Files) (e : Proposal) : Except String ByteArray := do
  let b ← e.plan.apply (fs e.dst) e.kind
  let _ ← inspect fs b e.command
  return b

structure Image where
  file : ByteArray
  recovery : Option (String × LinkDelta.Patch)

/-- Missing, malformed, stale and unsupported proposals use the
canonical sparse writer on precisely the same provider snapshot. -/
def repair (fs : Files) (e : Proposal) : Except String Image :=
  match attempt fs e with
  | .ok b => .ok ⟨b,none⟩
  | .error why => (update fs e.command.edit).map fun u => ⟨u.file,some (why,u.patch)⟩

def next (fs : Files) (e : Proposal) (out : Except String Image) :=
  publish fs e.dst (out.map Image.file)

def run : Files → List Proposal → List (Except String Image) × Files
  | fs, [] => ([],fs)
  | fs, e::es =>
    let out := repair fs e
    let tail := run (next fs e out) es
    (out::tail.1,tail.2)

end LinkGuardDynamic
