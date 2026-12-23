import LinkHistoryDynamicDriver
import LinkHistoryPlannedProofs
import LinkReferenceDynamicTlsLibrary

/-! Read a recorded link of the other linker as an edit of the project. The record has the arguments, the input files,
what the driver reported on the way and how the output changed. Libraries of the system come last in the command. -/
namespace LinkHistoryClients.Planned
open LinkDelta.Planned LinkHistoryDynamic LinkReference.Dynamic
open LinkObjects.Observed (Kind Plan casesToCheck)
open Relr.Elf

structure Entry where
  dst : Nat
  role : Role
  hosted : Bool
  command : Invocation
  raw : List ByteArray
  route : String
  log : List String

def libc := "libc.so.6"
def loader := "ld-linux-x86-64.so.2"

def Entry.system (e : Entry) := (e.command.args.reverse.takeWhile [libc,loader].contains).reverse

private def trim {α} (xs : List α) (n : Nat) := xs.take (xs.length - n)

/-- The command without the libraries of the system. -/
def Entry.user (e : Entry) := {e.command with args := trim e.command.args e.system.length}

def Entry.units (e : Entry) := trim e.raw e.system.length

/-- What the Lean linker reads: the same command, without the words on how the other linker itself has to run. -/
def Entry.source (e : Entry) : Source where
  args := "--flavor=ld.lld" :: e.command.args.filter (!["--no-fork","--threads=1","--stats","--incremental"].contains ·)
  file path := if (keyOf path).toOption.isSome then none else e.command.read path
  role := e.role
  hosted := e.hosted

def direct (q : Request) :=
  q.inputs.filterMap fun x => match x with
    | .object _ => none
    | .library n _ => some n

def Entry.client (e : Entry) (q : Request) : Client := ⟨e.dst,direct q,q.runtime,e.source⟩

/-- An output is not its own input, and a shared object has the name of its place. -/
def Entry.Canonical (e : Entry) (q : Request) :=
  (q.interp.isNone = true → e.dst = q.dst) ∧ e.dst ∉ keys q ∧ (keys q).Nodup

instance (e q) : Decidable (Entry.Canonical e q) := by unfold Entry.Canonical; infer_instance

/-- The driver read the system's libraries that the record has. -/
def Services (e : Entry) :=
  e.raw.length = (filenames e.command).length ∧
  ∀ i ∈ List.range e.system.length, ∃ b ∈ (e.raw[e.units.length+i]?).toList,
    (e.system[i]?.bind e.command.read).map ByteArray.data = some b.data

instance (e) : Decidable (Services e) := by unfold Services; infer_instance

/-- A loader that supplies the function for thread-local addresses, with its version. -/
def ExportsResolver (o : Relr.Dynamic.Mixed.Image) :=
  o.dir.soname = TlsUse.loader ∧
  ∃ i ∈ List.range o.raw.length,
    (o.raw[i]?).any (fun s => s.name == TlsUse.resolverName && s.info == 18 &&
      s.visibility == 0 && s.shndx != 0 && o.size i > 0) = true ∧
    o.ver.entries[i]? = some (some ⟨ascii "GLIBC_2.3",false,none⟩)

instance (o) : Decidable (ExportsResolver o) := by unfold ExportsResolver; infer_instance

def SystemImage (s : String) (b : ByteArray) :=
  if s = loader then ∃ o, Relr.Dynamic.Mixed.image ⟨b,0,none⟩ = .ok o ∧ ExportsResolver o
  else ∃ d, Relr.Dynamic.readDir b = .ok d ∧ d.soname = ascii libc

def service (s : String) (b : ByteArray) : Except String (PLift (SystemImage s b)) := do
  if own : s = loader then
    match k : Relr.Dynamic.Mixed.image ⟨b,0,none⟩ with
    | .error msg => throw msg
    | .ok o =>
      if good : ExportsResolver o then
        return ⟨by rw [SystemImage,ite_eq_left own]; exact ⟨o,k,good⟩⟩
      throw "missing versioned glibc resolver"
  else
    match k : Relr.Dynamic.readDir b with
    | .error msg => throw msg
    | .ok d =>
      if good : d.soname = ascii libc then
        return ⟨by rw [SystemImage,ite_eq_right own]; exact ⟨d,k,good⟩⟩
      throw "unexpected libc SONAME"

def Provided (e : Entry) (s : String) := ∃ b, e.command.read s = some b ∧ SystemImage s b

private def systems (e : Entry) : (xs : List String) → Except String (PLift (∀ s ∈ xs, Provided e s))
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

/-- The record agrees with itself and with the files that the other linker's tree has now. -/
structure Driver (s : Project) (e : Entry) where
  request : Request
  kind : Kind
  command : e.user.request = .ok request
  canonical : e.Canonical request
  current : Current s e.user request
  captured : Captured s e.user request e.units
  system : Services e
  supplied : ∀ path ∈ e.system, Provided e path
  route : e.route = kind.route
  events : e.log = driver e.command request kind e.system

def parse (s : Project) (e : Entry) : Except String (Driver s e) := do
  match parsed : e.user.request with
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
            throw "unrecognized dynamic call sequence"
          throw "different glibc inputs"
        throw "dynamic input bytes differ from driver snapshots"
      throw "stale input DSO or runtime snapshot"
    throw "unexpected client arguments"

variable {s t : Directory Source} {e : Entry}

/-- The driver read the shared objects that the tree has now. -/
theorem Driver.suppliers {s : Project} (h : Driver s e) {i} (member : i ∈ (e.client h.request).keys) :
    (s.native i).isSome = true ∧
    (s.native i).map ByteArray.data = (e.command.read (name i)).map ByteArray.data :=
  h.current i member

def Driver.change (d : Driver s.files e) (plan : Plan) : Change Source :=
  ⟨e.client d.request,d.kind,plan⟩

/-- The other linker refused these inputs, and so does ours. Its earlier output is unchanged. -/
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
    | .ok _ => throw "only native link refused"
  throw "inconsistent dynamic refusal or rollback"

theorem rollback {d : Driver s.files e} {before after}
    (bad : Rollback d before after) :
    advance policy true s (d.change .unchanged) = s ∧ .rollback ∈ d.kind.calls.runtime ∧
      s.files.native e.dst = some after ∧
      ∃ why, update s.files.reference ((e.client d.request).edit policy) = .error why := by
  obtain ⟨kind,prior,rfl,why,failed⟩ := bad
  refine ⟨?_,rolled kind,prior,why,(LinkDelta.Planned.failure _ _ failed).1⟩
  have missing : Plan.apply (s.files.native e.dst) d.kind .unchanged =
      .error "missing predecessor or mismatched repair plan" := by
    rw [prior]
    revert kind
    cases d.kind <;> intro h <;> first | rfl | contradiction
  unfold advance candidate
  simp only [Driver.change,Entry.client,missing]
  rfl

/-- What an accepted record says. The driver read these arguments and files, and went through the steps of this route,
also if a fast one never opened the objects. The output is installed, made by the reported stores, and compares equal. -/
theorem recorded (d : Driver s.files e) (ok : Consistent policy s) {plan : Plan}
    (accepted : candidate policy true s (d.change plan) = .ok t) :
    e.log = driver e.command d.request d.kind e.system ∧ e.route = d.kind.route ∧
    d.kind.calls.commit = [.publish,.ok,.clear,.success] ∧
    ∃ v : Live t (e.client d.request), LinkObjects.Observed.Produced (s.files.native e.dst) d.kind plan v.b := by
  obtain ⟨next,member,_,b,_,hb,made,_⟩ := published ok accepted
  obtain ⟨v⟩ := live next member
  have eq : v.b = b := Option.some.inj (v.second.symm.trans hb)
  have made : LinkObjects.Observed.Produced (s.files.native e.dst) d.kind plan b := made
  have good : d.kind.success := by
    have made := made
    generalize d.kind = k at made
    cases made with
    | full route => rcases route with rfl | rfl <;> rfl
    | hit | patch | replace => rfl
  exact ⟨d.events,d.route,(dispatched good).2.2.2,v,eq ▸ made⟩

end LinkHistoryClients.Planned
