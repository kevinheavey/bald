import LinkHistoryClientsElf
import LinkHistoryTlsDriver

/-! Decode the observed driver call, retaining the actual order of
startup objects, application inputs and trailing system libraries.
Record keys distinguish independent executable cache directories. -/
namespace LinkHistoryClients.Elf
open LinkHistoryDynamic LinkDelta.Dynamic LinkReference.Dynamic
open LinkObjects.Observed (Kind Plan casesToCheck)
open Relr.Elf

structure Entry where
  dst : Nat
  mode : Mode
  command : Invocation
  raw : List ByteArray
  route : String
  log : List String

def Mode.before : Mode → List String
  | .startup => ["Scrt1.o","crti.o","crtbeginS.o"]
  | .language => ["crti.o"]
  | _ => []

def Mode.after : Mode → List String
  | .startup => ["crtendS.o","crtn.o"]
  | .language => ["crtn.o"]
  | _ => []

def Mode.pie : Mode → Bool
  | .startup => true
  | _ => false

def libc := "libc.so.6"

def Entry.system (e : Entry) :=
  if e.mode.pie then [libc,LinkHistoryTls.loader] else LinkHistoryTls.system e.command

private def trim {α} (xs : List α) (n : Nat) := xs.take (xs.length - n)

def Entry.user (e : Entry) :=
  {e.command with args := trim e.command.args e.system.length}

def Entry.units (e : Entry) := trim e.raw e.system.length

def Entry.read (e : Entry) :=
  e.user.requestStarting (e.mode.before.headD "main.o")

def direct (q : Request) :=
  q.inputs.filterMap fun x => match x with
    | .object _ => none
    | .library n _ => some n

def objects (q : Request) :=
  q.inputs.filterMap fun x => match x with
    | .library .. => none
    | .object b => some b

def Entry.sources (e : Entry) (q : Request) :=
  trim ((objects q).drop e.mode.before.length) e.mode.after.length

def Entry.client (e : Entry) (q : Request) : Client :=
  ⟨e.dst,direct q,q.runtime,
    ⟨e.mode,q.interp.getD q.soname,e.sources q,q.now,q.runpath,q.output⟩⟩

def Entry.Canonical (e : Entry) (q : Request) :=
  let obj := e.sources q
  let args := "main.o" :: (List.range (obj.length - 1)).map (fun i => s!"more{i}.o")
  q.interp.isSome = e.mode.pie ∧ (q.interp.isNone → e.dst = q.dst) ∧
  e.dst ∉ keys q ∧ (keys q).Nodup ∧ obj.isEmpty = false ∧
  q.script.active = false ∧ q.binding = .ordinary ∧
  q.inputs.all (fun x => match x with | .library _ flag => !flag | _ => true) = true ∧
  filenames e.command = e.mode.before ++ args ++ e.mode.after ++ (direct q).map name ++ e.system

instance (e q) : Decidable (Entry.Canonical e q) := by unfold Entry.Canonical; infer_instance

def Services (e : Entry) :=
  e.raw.length = (filenames e.command).length ∧
  ∀ i ∈ List.range e.system.length, ∃ b ∈ (e.raw[e.units.length+i]?).toList,
    (e.system[i]?.bind e.command.read).map ByteArray.data = some b.data

instance (e) : Decidable (Services e) := by unfold Services; infer_instance

def SystemImage (s : String) (b : ByteArray) :=
  if s = LinkHistoryTls.loader then
    ∃ o, Relr.Dynamic.Mixed.image ⟨b,0,none⟩ = .ok o ∧ LinkHistoryTls.ExportsResolver o
  else ∃ d, Relr.Dynamic.readDir b = .ok d ∧ d.soname = ascii libc

private def service (s : String) (b : ByteArray) : Except String (PLift (SystemImage s b)) := do
  if loader : s = LinkHistoryTls.loader then
    match k : Relr.Dynamic.Mixed.image ⟨b,0,none⟩ with
    | .error msg => throw msg
    | .ok o =>
      if good : LinkHistoryTls.ExportsResolver o then
        return ⟨by rw [SystemImage,ite_eq_left loader]; exact ⟨o,k,good⟩⟩
      throw "missing glibc resolver"
  else
    match k : Relr.Dynamic.readDir b with
    | .error msg => throw msg
    | .ok d =>
      if good : d.soname = ascii libc then
        return ⟨by rw [SystemImage,ite_eq_right loader]; exact ⟨d,k,good⟩⟩
      throw "unexpected libc SONAME"

def Provided (e : Entry) (s : String) := ∃ b, e.command.read s = some b ∧ SystemImage s b

private def systems (e : Entry) : (xs : List String) →
    Except String (PLift (∀ s ∈ xs, Provided e s))
  | [] => .ok ⟨by simp⟩
  | s :: ss => do
    match read : e.command.read s with
    | none => throw "missing service"
    | some b =>
      let ⟨ok⟩ ← service s b
      let ⟨tail⟩ ← systems e ss
      return ⟨by
        intro a h
        rcases List.mem_cons.mp h with rfl | ht
        · exact ⟨b,read,ok⟩
        · exact tail a ht⟩

structure Driver (s : Project) (e : Entry) where
  request : Request
  kind : Kind
  command : e.read = .ok request
  canonical : e.Canonical request
  current : Current s e.user request
  captured : Captured s e.user request e.units
  system : Services e
  supplied : ∀ path ∈ e.system, Provided e path
  route : e.route = kind.route
  events : e.log = driver e.command request kind e.system

def parse (s : Project) (e : Entry) : Except String (Driver s e) := do
  match parsed : e.read with
  | .error msg => throw msg
  | .ok q =>
    if cmd : e.Canonical q then
      if cur : Current s e.user q then
        if raw : Captured s e.user q e.units then
          if srv : Services e then
            let ⟨files⟩ ← systems e e.system
            for k in casesToCheck do
              if same : e.route = k.route then
                if calls : e.log = driver e.command q k e.system then
                  return ⟨q,k,parsed,cmd,cur,raw,srv,files,same,calls⟩
            throw "different client driver trace"
          throw "different glibc inputs"
        throw "different client driver inputs"
      throw "stale dependency snapshot"
    throw "unexpected client arguments"

theorem Driver.suppliers {s : Project} {e : Entry} (h : Driver s e)
    {i} (member : i ∈ (e.client h.request).keys) :
    (s.native i).isSome = true ∧
    (s.native i).map ByteArray.data = (e.command.read (name i)).map ByteArray.data :=
  h.current i member

variable {s : Directory Source} {e : Entry}

def Driver.change (d : Driver s.files e) (plan : Plan) : Change Source :=
  ⟨e.client d.request,d.kind,plan⟩

def Driver.stage (d : Driver s.files e) (plan : Plan) :=
  candidate policy true s (d.change plan)

def Rollback (d : Driver s.files e) (before after : ByteArray) :=
  d.kind.success = false ∧ s.files.native e.dst = some before ∧ after = before ∧
    ∃ msg, rebuild s.files.reference ((e.client d.request).edit policy) = .error msg

def refusal (d : Driver s.files e) (before after : ByteArray) :
    Except String (PLift (Rollback d before after)) := do
  if ok : d.kind.success = false ∧
      (s.files.native e.dst).map ByteArray.data = some before.data ∧ after.data = before.data then
    match result : rebuild s.files.reference ((e.client d.request).edit policy) with
    | .error why =>
      return ⟨by
        refine ⟨ok.1,?_,congrArg ByteArray.mk ok.2.2,why,result⟩
        have last := ok.2.1
        cases h : s.files.native e.dst <;> simp [h] at last
        exact congrArg some (congrArg ByteArray.mk last)⟩
    | .ok _ => throw "one-sided linker refusal"
  throw "inconsistent rollback"

end LinkHistoryClients.Elf
