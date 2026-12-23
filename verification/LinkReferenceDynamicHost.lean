import LinkReferenceDynamicHostScope

/-! Shared objects may leave strong unversioned references to the
executable that will dlopen them. Preserve each request as undefined.
A host snapshot can additionally discharge the resulting obligations. -/
namespace LinkReference.Dynamic.Host
open Relr.Elf Relr.Dynamic

/-- What a shared object asks of others: the number and import of each undefined symbol, which of
them only the host can supply, and which symbols are called. -/
structure Asked where
  soname : Name
  rows : List (Nat × Import)
  required : Import → Bool
  branch : Nat → Bool

def required (j : Asked) (i : Import) := j.required i

def requested (j : Asked) := j.rows.any fun r => required j r.2

def _root_.LinkReference.Dynamic.Job.asked (j : Job) : Asked where
  soname := j.soname
  rows := j.imports.indexed.map fun (k,i) => (k+1,i)
  required := Extended.deferred j
  branch sym := j.calls.any (·.sym == sym) || j.fixups.indirect.any (fun a => a.sym == sym && a.operand.branch)

instance : Coe Job Asked := ⟨Job.asked⟩

/-- A plugin may use STT_NOTYPE for a call. Check the use as well as
the imported type, so that a same-named data object cannot be called. -/
def Kind (j : Asked) (k : Nat) (i : Import) (r : DynSym) :=
  let ty := r.info%16
  (r.info/16 = 1 ∨ r.info/16 = 2 ∨ r.info = 0xa1) ∧ r.shndx < 0xff00 ∧ (ty = 1 ∨ ty = 2) ∧ (i.kind = 0 ∨ i.kind = ty) ∧
    (j.branch k → ty = 2)

instance (j k i r) : Decidable (Kind j k i r) := by
  unfold Kind
  infer_instance

abbrev image := Provider.image

def localObjects (hosts : List Mixed.Image) (os : List Dso) :=
  os.filter fun d => fresh hosts d.dir.soname

def scope (hosts : List Mixed.Image) (os : List Dso) :=
  (Runtime.entries hosts).map Runtime.Entry.sym ++ scopeOf (localObjects hosts os)

def Supplied (j : Asked) (k : Nat) (i : Import) (hosts : List Mixed.Image) (os : List Dso)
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

def Obligation (j : Asked) (o : Dso) (hosts : List Mixed.Image) (os : List Dso) (k : Nat) (i : Import) :=
  ∃ s ∈ o.symbols[k]?.toList, s.name = i.name ∧
    (required j i → i.version = none ∧ s.versionName = none ∧
      s.defined = false ∧ s.weak = false ∧ s.visibility = 0 ∧ s.bindLocal = false ∧
      ∃ r ∈ o.rs, r.expr.ref = some s) ∧
    (hosts ≠ [] → required j i ∨ selectedHost hosts os s → Supplied j k i hosts os s)

instance (j o hosts os k i) : Decidable (Obligation j o hosts os k i) := by
  unfold Obligation
  infer_instance

def pending (j : Asked) (r : Relr.Dynamic.Request) :=
  r.expr.ref.any fun s => !s.defined && s.versionName.isNone &&
    j.rows.any (fun r => required j r.2 && s.name == r.2.name)

/-- Even without a host all ordinary dependencies, versions and
relocations outside the explicit pending set must be valid. -/
def ready (j : Asked) (hosts : List Mixed.Image) (os : List Dso) (d : Dso) :=
  let scope := if fresh hosts d.dir.soname then scope hosts os else scope hosts []
  let remaining := if hosts.isEmpty && d.dir.soname == j.soname then
      d.rs.filter (!pending j ·)
    else d.rs
  d.src.machine == 62 && d.src.library d.dir && Lazy.respectsRelro policy d &&
    Lazy.resolverHeader policy d && needsMet true [] os d && Lazy.apart d.rs &&
    applies scope d.mem remaining && (hosts.isEmpty || Lazy.ready policy scope d)

/-- A shared object with these libraries, opened by this program. Without a program, what it
asks of one stays open. -/
structure Scoped (j : Asked) (src : Source) (libraries : List Source) (exe : Option ByteArray) where
  obj : Dso
  root : obj.src = src
  files : List Dso
  read : files.map Dso.src = libraries
  order : List Name
  discovered : discover obj.node (files.map Dso.node) = .ok order
  objects : List Dso
  ordered : objects = obj :: orderedObjects files order
  exactOrder : objects.map (·.dir.soname) = order
  hosts : List Mixed.Image
  loaded : Startup exe (files.map image) hosts
  newRoot : fresh hosts obj.dir.soname
  supplied : exe.isSome = !hosts.isEmpty
  distinct : (hosts.map (·.dir.soname) ++ (localObjects hosts objects).map (·.dir.soname)).Nodup
  separate : Runtime.separate (hosts ++ (localObjects hosts objects).map image)
  openable : exe.isSome → ∀ d ∈ localObjects hosts objects, d.dir.noOpen = false
  requiredRows : ∀ ki ∈ j.rows, Obligation j obj hosts objects ki.1 ki.2
  valid : objects.all (ready j hosts objects)

structure Certificate (j : Job) (b : ByteArray) (exe : Option ByteArray) extends Scoped j (j.root b) j.libraries exe where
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

def openIn (j : Asked) (root : Source) (libraries : List Source) (exe : Option ByteArray) :
    Except String (Scoped j root libraries exe) := do
  let ⟨o,src⟩ ← readLazyObject root
  let ⟨files,filesRead⟩ ← readAllWith readLazyObject libraries
  let ⟨order,hd⟩ ← (show Except String {order // discover o.node (files.map Dso.node) = .ok order} from
    match _h : discover o.node (files.map Dso.node) with
    | .error e => .error e
    | .ok names => .ok ⟨names,rfl⟩)
  let os := o::orderedObjects files order
  let ⟨ord⟩ ← ensure (os.map (·.dir.soname) = order) "inconsistent dependency order"
  let ⟨hs,hh⟩ ← host exe (files.map image)
  let ⟨root⟩ ← ensure (fresh hs o.dir.soname) "plugin already in host scope"
  let localOs := localObjects hs os
  let ⟨present⟩ ← ensure (exe.isSome = !hs.isEmpty) "missing host"
  let ⟨distinct⟩ ← ensure (hs.map (·.dir.soname) ++ localOs.map (·.dir.soname)).Nodup "duplicate host identity"
  let ⟨separate⟩ ← ensure (Runtime.separate (hs ++ localOs.map image)) "overlapping host or library"
  let ⟨openable⟩ ← ensure (exe.isSome → ∀ d ∈ localOs, d.dir.noOpen = false)
    "shared object cannot be dlopen()ed"
  let ⟨obligations⟩ ← ensure (∀ ki ∈ j.rows, Obligation j o hs os ki.1 ki.2)
    "missing or incompatible host definition"
  let ⟨ready⟩ ← ensure (os.all (ready j hs os)) "invalid plugin dependencies or bindings"
  return ⟨o,src,files,filesRead,order,hd,os,rfl,ord,hs,hh,root,present,distinct,separate,openable,obligations,ready⟩

def audit (j : Job) (b : ByteArray) (exe : Option ByteArray) :
    Except String (Certificate j b exe) := do
  need (j.startup.isNone && (requested j || exe.isSome)) "expected a plugin or host executable"
  let s ← openIn j (j.root b) j.libraries exe
  let o := s.obj
  let l := plan j
  let ⟨pub⟩ ← ensure (Publishes j o) "dynamic publication differs"
  let ⟨coverage⟩ ← ensure (Covered j o) "unmapped contribution"
  let ⟨bytes⟩ ← ensure (l.Present b) "changed ELF field or payload"
  let prot ← Protection.check j l.spots b
  let ⟨calls⟩ ← ensure (Calls j l.spots b) "invalid plugin PLT"
  let ⟨frames⟩ ← ensure (Frames.check j.ranges b true) "invalid unwind index"
  let ⟨installed⟩ ← ensure (j.fixups.Installed l.spots b o) "invalid GOT or pointer"
  let ⟨fields⟩ ← ensure (LocalFields j l.spots b o) "invalid displacement"
  return ⟨s,pub,coverage,bytes,prot.down,calls,frames,installed,fields⟩

def link (j : Job) (exe : Option ByteArray) : Except String ByteArray := do
  let some b := (plan j).build | throw "invalid dynamic layout"
  let _ ← audit j b exe
  return b

end LinkReference.Dynamic.Host
