import DynRuntimeElf
import LinkReferenceDynamic

/-! Shared objects may leave strong unversioned references to the
executable that will dlopen them. Preserve each request as undefined.
A host snapshot can additionally discharge the resulting obligations. -/
namespace LinkReference.Dynamic.Host
open Relr.Elf Relr.Dynamic

def required (j : Job) (i : Import) :=
  i.provider.isEmpty && !j.weakImports.contains i

def requested (j : Job) := j.imports.any (required j)

def source (b : ByteArray) : Source :=
  ⟨b,if number b 16 2 == 3 then 2^45 else 0,some (ascii "<host>")⟩

def host (exe : Option ByteArray) : Except String (List Mixed.Image) := do
  let some b := exe | return []
  let o ← Mixed.image (source b)
  immutableLookup o.src o.dir o.raw.length
  need (o.src.machine == 62 && o.dir.ss.any (·.kind == 3)) "expected a dynamic host executable"
  return [o]

def branch (j : Job) (sym : Nat) :=
  j.calls.any (·.sym == sym) || j.fixups.indirect.any (fun a => a.sym == sym && a.operand.branch)

/-- A plugin may use STT_NOTYPE for a call. Check the use as well as
the imported type, so that a same-named data object cannot be called. -/
def Kind (j : Job) (k : Nat) (i : Import) (r : DynSym) :=
  let ty := r.info%16
  (r.info/16 = 1 ∨ r.info/16 = 2) ∧ r.shndx < 0xff00 ∧ (ty = 1 ∨ ty = 2) ∧ (i.kind = 0 ∨ i.kind = ty) ∧
    (branch j k → ty = 2)

instance (j k i r) : Decidable (Kind j k i r) := by
  unfold Kind
  infer_instance

abbrev image := Provider.image

def scope (hosts : List Mixed.Image) (os : List Dso) :=
  (Runtime.entries hosts).map Runtime.Entry.sym ++ scopeOf os

def Supplied (j : Job) (k : Nat) (i : Import) (hosts : List Mixed.Image) (os : List Dso)
    (s : Relr.Dynamic.Symbol) :=
  ∃ x ∈ Runtime.entries hosts, publicRow x.sym ∧ Kind j k i x.raw ∧
    x.sym.addr + max 1 x.size < 2^47 ∧ search false (scope hosts os) s = some x.sym ∧
    resolve (scope hosts os) s = some x.sym.addr ∧
    ((Runtime.entries hosts).filter (·.sym == x.sym)).length = 1 ∧
    ∃ h ∈ hosts, x.sym.owner = h.dir.soname ∧
      Runtime.permission h x.raw.value (max 1 x.size) (if x.raw.info%16 == 2 then 0 else 2)

instance (j k i hosts os s) : Decidable (Supplied j k i hosts os s) := by
  unfold Supplied
  infer_instance

/-- An executable can also supply a weak import or preempt a direct
dependency. In both cases the actual winner must fit the use. -/
def selectedHost (hosts : List Mixed.Image) (os : List Dso) (s : Relr.Dynamic.Symbol) :=
  (search false (scope hosts os) s).any fun w => hosts.any (·.dir.soname == w.owner)

def Obligation (j : Job) (o : Dso) (hosts : List Mixed.Image) (os : List Dso) (k : Nat) (i : Import) :=
  ∃ s ∈ o.symbols[k]?.toList, s.name = i.name ∧
    (required j i → i.version = none ∧ s.versionName = none ∧
      s.defined = false ∧ s.weak = false ∧ s.visibility = 0 ∧ s.bindLocal = false ∧
      ∃ r ∈ o.rs, r.expr.ref = some s) ∧
    (hosts ≠ [] → required j i ∨ selectedHost hosts os s → Supplied j k i hosts os s)

instance (j o hosts os k i) : Decidable (Obligation j o hosts os k i) := by
  unfold Obligation
  infer_instance

def pending (j : Job) (r : Request) :=
  r.expr.ref.any fun s => !s.defined && s.versionName.isNone &&
    j.imports.any (fun i => required j i && s.name == i.name)

/-- Even without a host all ordinary dependencies, versions and
relocations outside the explicit pending set must be valid. -/
def ready (j : Job) (hosts : List Mixed.Image) (os : List Dso) (d : Dso) :=
  let scope := scope hosts os
  let remaining := if hosts.isEmpty && d.dir.soname == j.soname then
      d.rs.filter (!pending j ·)
    else d.rs
  d.src.machine == 62 && d.src.elfType == 3 && Lazy.respectsRelro policy d &&
    Lazy.resolverHeader policy d && needsMet true [] os d && Lazy.apart d.rs &&
    applies scope d.mem remaining && (hosts.isEmpty || Lazy.ready policy scope d)

structure Certificate (j : Job) (b : ByteArray) (exe : Option ByteArray) where
  obj : Dso
  root : obj.src = j.root b
  files : List Dso
  read : files.map Dso.src = j.libraries
  order : List Name
  discovered : discover obj.node (files.map Dso.node) = .ok order
  objects : List Dso
  ordered : objects = obj :: orderedObjects files order
  exactOrder : objects.map (·.dir.soname) = order
  hosts : List Mixed.Image
  loaded : host exe = .ok hosts
  supplied : exe.isSome = !hosts.isEmpty
  distinct : (hosts.map (·.dir.soname) ++ objects.map (·.dir.soname)).Nodup
  separate : Runtime.separate (hosts ++ objects.map image)
  requiredRows : ∀ ki ∈ j.imports.indexed, Obligation j obj hosts objects (ki.1+1) ki.2
  valid : objects.all (ready j hosts objects)
  published : Publishes j obj
  covered : Covered j obj
  present : (plan j).Present b
  protection : Protection.Matches j (plan j).spots b
  calls : Calls j (plan j).spots b
  frames : Frames.check j.ranges b true
  installed : j.fixups.Installed (plan j).spots b obj
  fields : LocalFields j (plan j).spots b obj

private def ensure (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

def audit (j : Job) (b : ByteArray) (exe : Option ByteArray) :
    Except String (Certificate j b exe) := do
  need (j.startup.isNone && (requested j || exe.isSome)) "expected a plugin or host executable"
  let ⟨o,src⟩ ← readLazyObject (j.root b)
  let ⟨files,filesRead⟩ ← readAllWith readLazyObject j.libraries
  let ⟨order,hd⟩ ← (show Except String {order // discover o.node (files.map Dso.node) = .ok order} from
    match _h : discover o.node (files.map Dso.node) with
    | .error e => .error e
    | .ok names => .ok ⟨names,rfl⟩)
  let os := o::orderedObjects files order
  let ⟨ord⟩ ← ensure (os.map (·.dir.soname) = order) "inconsistent dependency order"
  match hh : host exe with
  | .error e => throw e
  | .ok hs =>
    let ⟨present⟩ ← ensure (exe.isSome = !hs.isEmpty) "missing host"
    let ⟨distinct⟩ ← ensure (hs.map (·.dir.soname) ++ os.map (·.dir.soname)).Nodup "duplicate host identity"
    let ⟨separate⟩ ← ensure (Runtime.separate (hs ++ os.map image)) "overlapping host or library"
    let ⟨obligations⟩ ← ensure (∀ ki ∈ j.imports.indexed, Obligation j o hs os (ki.1+1) ki.2)
      "missing or incompatible host definition"
    let ⟨ready⟩ ← ensure (os.all (ready j hs os)) "invalid plugin dependencies or bindings"
    let l := plan j
    let ⟨pub⟩ ← ensure (Publishes j o) "dynamic publication differs"
    let ⟨coverage⟩ ← ensure (Covered j o) "unmapped contribution"
    let ⟨bytes⟩ ← ensure (l.Present b) "changed ELF field or payload"
    let prot ← Protection.check j l.spots b
    let ⟨calls⟩ ← ensure (Calls j l.spots b) "invalid plugin PLT"
    let ⟨frames⟩ ← ensure (Frames.check j.ranges b true) "invalid unwind index"
    let ⟨installed⟩ ← ensure (j.fixups.Installed l.spots b o) "invalid GOT or pointer"
    let ⟨fields⟩ ← ensure (LocalFields j l.spots b o) "invalid displacement"
    return ⟨o,src,files,filesRead,order,hd,os,rfl,ord,hs,hh,present,distinct,separate,obligations,ready,
      pub,coverage,bytes,prot.down,calls,frames,installed,fields⟩

def link (j : Job) (exe : Option ByteArray) : Except String ByteArray := do
  let some b := (plan j).build | throw "invalid dynamic layout"
  let _ ← audit j b exe
  return b

end LinkReference.Dynamic.Host
