import LinkHistoryTlsDriver

/-! Evaluate each TLS command against the preceding native and Lean
publications. A patch or replacement must first reconstruct its
candidate using only the previous bytes and observed stores. -/
namespace LinkHistoryTls
open LinkDelta.Dynamic LinkReference.Dynamic
open LinkHistoryDynamic (Project Record Role Outcome)
open LinkObjects.Observed (Kind Plan Produced)
open Relr.Elf

def target (r : Request) (role : Role) (extra : List String) (files : Files) :
    Except String Target := do
  need (r.interp.isNone && !r.script.active && r.binding == .ordinary &&
    r.version.isNone && r.runtime.isEmpty) "expected a TLS DSO"
  let f ← r.select files
  need f.runtime.isEmpty "expected direct TLS dependencies"
  match role with
  | .provider =>
    need (f.direct.isEmpty && extra.isEmpty && r.runpath.isNone) "expected leaf provider"
    let j ← Tls.prepare r.soname f.objects r.now r.output
    Selection.check f j.needed
    return .provider j
  | .consumer =>
    let x ← TlsUse.prepare r.soname f.objects (f.direct.map InputFile.bytes) r.now r.runpath r.output
    Selection.check f (x.modules.map (·.name))
    need (x.job.needed.contains TlsUse.loader == !extra.isEmpty) "different glibc dependencies"
    need (x.modules.map (·.file.data) == f.direct.map (·.bytes.data)) "changed module order"
    return .consumer x
  | _ => throw "unknown TLS history role"

variable {s : Project} {r : Record}

def Command.edit (c : Command s r) : Edit :=
  ⟨c.request.dst,target c.request r.role (system r.command)⟩

inductive Agreement (b ref : ByteArray) : Target → Target → Type where
  | provider {j k} (p : Provider ref) (q : Provider b) :
      p.mod.name = j.soname → q.mod.name = k.soname → Same p q →
      Agreement b ref (.provider j) (.provider k)
  | consumer {x y} : Consumers x y ref b → Agreement b ref (.consumer x) (.consumer y)

def agree (b ref : ByteArray) : (x y : Target) → x.fresh = .ok ref →
    Except String (Agreement b ref x y)
  | .provider j, .provider k, _ => do
    let p ← decode ref 1 (Tls.delta j)
    let q ← decode b 1 (Tls.delta k)
    if ok : p.mod.name = j.soname ∧ q.mod.name = k.soname ∧ Same p q then
      return .provider p q ok.1 ok.2.1 ok.2.2
    throw "different TLS symbols or template"
  | .consumer x, .consumer y, h => do return .consumer (← compare x y ref b h)
  | _, _, _ => throw "inconsistent TLS jobs"

structure Publication (c : Command s r) (p : Plan) (b : ByteArray) where
  fresh : Target
  native : Target
  reference : ByteArray
  success : c.kind.success
  produced : Produced (s.native c.request.dst) c.kind p b
  prepared : c.edit.prepare s.reference = .ok fresh
  inputs : c.edit.prepare s.native = .ok native
  linked : fresh.fresh = .ok reference
  agreement : Agreement b reference fresh native

def publish (c : Command s r) (p : Plan) (b : ByteArray) :
    Except String (Publication c p b) := do
  if ok : c.kind.success then
    match made : p.apply (s.native c.request.dst) c.kind with
    | .error e => throw e
    | .ok candidate =>
      match hf : c.edit.prepare s.reference, hn : c.edit.prepare s.native with
      | .error e, _ | _, .error e => throw e
      | .ok x, .ok y =>
        match built : x.fresh with
        | .error e => throw e
        | .ok ref =>
          let same ← agree candidate ref x y built
          if h : candidate.data = b.data then
            have eq : candidate = b := congrArg ByteArray.mk h
            return ⟨x,y,ref,ok,eq ▸ LinkObjects.Observed.produced made,hf,hn,built,eq ▸ same⟩
          throw "TLS stores differ from publication"
  throw "unsuccessful TLS producer"

def Refusal (c : Command s r) (before after : ByteArray) :=
  c.kind.success = false ∧ s.native c.request.dst = some before ∧ before = after ∧
    ∃ msg, rebuild s.reference c.edit = .error msg

def Verified (c : Command s r) : Outcome → Type
  | .published p b => Publication c p b
  | .refused before after => PLift (Refusal c before after)

def checkOutcome (c : Command s r) : (o : Outcome) → Except String (Verified c o)
  | .published p b => publish c p b
  | .refused before after => do
    match prev : s.native c.request.dst, built : rebuild s.reference c.edit with
    | some old, .error msg =>
      if ok : c.kind.success = false ∧ old.data = before.data ∧ before.data = after.data then
        return ⟨ok.1,prev.trans (congrArg (fun d => some (ByteArray.mk d)) ok.2.1),
          congrArg ByteArray.mk ok.2.2,msg,built⟩
      throw "invalid TLS rollback"
    | _, _ => throw "missing TLS predecessor or refusal"

structure Checked (s : Project) (r : Record) where
  command : Command s r
  validated : Verified command r.outcome

def verify (s : Project) (r : Record) : Except String (Checked s r) := do
  let c ← parse s r
  return ⟨c,← checkOutcome c r.outcome⟩

def Checked.next (a : Checked s r) : Project :=
  match r.outcome with
  | .published _ b =>
    ⟨LinkDelta.Dynamic.publish s.reference a.command.request.dst (incremental s.reference a.command.edit),
      install s.native a.command.request.dst b⟩
  | .refused .. => s

def replay : Project → List Record → Except String Project
  | s, [] => .ok s
  | s, r :: rs => do
    let a ← verify s r
    replay a.next rs

end LinkHistoryTls
