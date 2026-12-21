import LinkHistoryTlsCalls
import LinkHistoryDynamicRecords

/-! Specialize the dynamic driver record to TLS DSOs. An explicit
trailing glibc loader supplies the ABI implicit in the Lean command.
Verify its input snapshot and the versioned resolver definition. -/
namespace LinkHistoryTls
open LinkHistoryDynamic LinkDelta.Dynamic LinkReference.Dynamic
open LinkObjects.Observed (Kind casesToCheck)

def loader := "ld-linux-x86-64.so.2"

def ExportsResolver (o : Relr.Dynamic.Mixed.Image) :=
  o.dir.soname = TlsUse.loader ∧
  ∃ i ∈ List.range o.raw.length,
    (o.raw[i]?).any (fun s => s.name == TlsUse.resolverName && s.info == 18 &&
      s.visibility == 0 && s.shndx != 0 && o.size i > 0) = true ∧
    o.ver.entries[i]? = some (some ⟨ascii "GLIBC_2.3",false,none⟩)

instance (o) : Decidable (ExportsResolver o) := by
  unfold ExportsResolver
  infer_instance

def system (v : Invocation) :=
  if v.args.getLast? == some loader then [loader] else []

def user (v : Invocation) := if (system v).isEmpty then v else {v with args := v.args.dropLast}

def units (r : Record) := if (system r.command).isEmpty then r.raw else r.raw.dropLast

def Service (r : Record) : Prop :=
  system r.command = [] ∨
  ∃ b o, r.command.read loader = some b ∧ r.raw.getLast? = some b ∧
    Relr.Dynamic.Mixed.image ⟨b,0,none⟩ = .ok o ∧ ExportsResolver o

private def service (r : Record) : Except String (PLift (Service r)) := do
  if unused : system r.command = [] then return ⟨.inl unused⟩
  match read : r.command.read loader, arg : r.raw.getLast? with
  | some b, some file =>
    if same : b.data = file.data then
      match found : Relr.Dynamic.Mixed.image ⟨b,0,none⟩ with
      | .error e => throw e
      | .ok o =>
        if ok : ExportsResolver o then
          have eq : b = file := congrArg ByteArray.mk same
          return ⟨.inr ⟨b,o,read,eq.symm ▸ arg,found,ok⟩⟩
        throw "missing versioned glibc resolver"
    throw "different glibc loader input"
  | _,_ => throw "missing trailing loader"

structure Command (s : Project) (r : Record) where
  request : Request
  kind : Kind
  parsed : (user r.command).request = .ok request
  current : Current s (user r.command) request
  files : Captured s (user r.command) request (units r)
  loaderInput : Service r
  route : r.route = kind.route
  events : r.log = driver r.command request kind (system r.command)

def parse (s : Project) (r : Record) : Except String (Command s r) := do
  let passed ← service r
  let v := user r.command
  match read : v.request with
  | .error e => throw e
  | .ok q =>
    if current : Current s v q then
      if files : Captured s v q (units r) then
        for k in casesToCheck do
          if route : r.route = k.route then
            if calls : r.log = driver r.command q k (system r.command) then
              return ⟨q,k,read,current,files,passed.down,route,calls⟩
        throw "wrong TLS driver trace"
      throw "TLS input differs from driver snapshot"
    throw "stale TLS provider"

end LinkHistoryTls
