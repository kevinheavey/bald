import LinkReferenceDynamicResolver
import LinkReferenceDynamicLibcObjects

/-! The ordinary reader models only eight-byte relocations. Keep that
contract and use the mixed reader for images with variable-sized
reservations. Both readers check the same writer layout. -/
namespace LinkReference.Dynamic.Extended
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)

def relas (j : Job) (m : Map) : List Record :=
  let packed := (j.packedPointers m).map fun p => Record.mk (p.site m) 8 0 (p.value m) false
  let main := j.dynamicRows m (j.fixups.relas m j.output.packRelative)
  let plt := j.jumps.indexed.map fun (i,sym) => Record.mk (PltX86.slot (bases m) i) 7 sym 0 true
  packed ++ main.map (fun r => Record.mk (addr m r.label+r.offset) r.kind r.sym r.addend false) ++ plt

def Published (j : Job) (b : ByteArray) (o : Image) :=
  let m := (plan j).spots
  let v := j.versions
  o.dir.soname = j.soname ∧ o.dir.needed = j.needed ∧ o.raw = expected j m ∧
  o.ver.entries = v.entries ∧ o.ver.definitions = v.definitions ∧
  o.ver.requirements = v.providers.flatMap (fun n => v.required.filter (·.1 == n)) ∧
  o.ver.hiddenGlobals = v.hiddenGlobals ∧
  Lazy.eager policy o.dir.ts = j.now ∧ SearchPath j b o.dir ∧
  j.output.hashStyle.Matches m o.dir.ts ∧ (Runtime.records o).toOption = some (relas j m) ∧
  (∀ p ∈ j.pieces, let a := addr m p.label
    a % p.align = 0 ∧ (p.content.length > 0 →
      Relr.Mapping.mapRange o.dir.ss b.size a p.content.length = some a)) ∧
  (∀ r ∈ j.fixups.indirect, r.operand.Intact b (addr m ".text"+r.offset)) ∧
  (∀ r ∈ j.fixups.fixed, r.operand.Intact b (addr m ".text"+r.offset)) ∧
  j.output.loader.Matches o.dir j.startup.isSome

instance (j b o) : Decidable (Published j b o) := by
  unfold Published
  infer_instance

/-- A glibc link supplies a checked startup entry. As in the ordinary
reader the system ABI is outside the application lookup scope. -/
def system (main : Option Nat) (name : Name) := main.isSome && name == Libc.soname

/-- What the search and the relocations of a group depend on: the first object's name, its
libraries, its import at each symbol number, and which imports only a host can supply. -/
structure Object where
  soname : Name
  libraries : List Source
  import_ : Nat → Option Import
  required : Import → Bool

/-- Neither a provider nor permission to stay undefined. -/
def deferred (j : Job) (i : Import) := i.provider.isEmpty && !j.weakImports.contains i

def _root_.LinkReference.Dynamic.Job.object (j : Job) : Object :=
  ⟨j.soname,j.libraries,fun k => j.imports[k-1]?,deferred j⟩

instance : Coe Job Object := ⟨Job.object⟩

def external (j : Object) (main : Option Nat) (r : Record) :=
  r.index != 0 && (j.import_ r.index).any (fun i => system main i.provider)

def Startup (j : Job) (b : ByteArray) (o : Image) (main : Option Nat) :=
  ∀ pc ∈ main.toList,
    Libc.EntryAt j (plan j).spots pc b o.dir.needed o.raw o.ver ∧
    ∀ i ∈ j.imports, i.provider = Libc.soname → i ∈ Libc.start::Libc.functions

instance (j b o main) : Decidable (Startup j b o main) := by
  unfold Startup
  infer_instance

def rootNode (main : Option Nat) (o : Image) : Node :=
  ⟨o.dir.soname,o.dir.needed.filter (!system main ·)⟩

def satisfied (main : Option Nat) (os : List Image) (root : Image) :=
  root.ver.requirements.all fun (n,v) => root.dir.needed.contains n &&
    (system main n || os.any fun d => d.dir.soname == n && d.ver.definitions.contains v)

def config (answer : Ifunc.Returns) : Runtime.Config :=
  ⟨.lazy,false,answer,0,fun _ => none,0⟩

def ready (c : Runtime.Cell) :=
  match c.action with
  | .jump _ none => false
  | _ => true

/-- Previously loaded objects take part in lookup but are never
relocated again. Only a plugin written without a host may defer its
explicit unversioned host imports. -/
structure Context where
  hosts : List Image := []
  defer : Bool := false

def Context.localFiles (ctx : Context) (files : List Image) :=
  match ctx.hosts with
  | [] => files
  | hs => files.filter fun o => !hs.any (·.dir.soname == o.dir.soname)

def application (j : Object) (main : Option Nat) (o : Image) (r : Record) (ctx : Context := {}) :=
  !r.padding && (o.dir.soname != j.soname || (!external j main r &&
    !(ctx.defer && r.index != 0 && (j.import_ r.index).any j.required)))

def batch (j : Object) (main : Option Nat) (os : List Image)
    (answer : Ifunc.Returns) (ctx : Context) (o : Image) : Except String (List Runtime.Cell) := do
  immutableLookup o.src o.dir o.raw.length
  let rows ← Runtime.records o
  let rs := rows.filter fun r => application j main o r ctx
  let cs ← rs.mapM (Runtime.lowerCell (config answer) os [] o)
  need (cs.all ready) "unresolved application call"
  return cs

structure Group (j : Object) (main : Option Nat) (root : Image) (answer : Ifunc.Returns) (ctx : Context := {}) where
  files : List Image
  read : j.libraries.mapM Mixed.image = .ok files
  order : List Name
  discovery : discover (rootNode main root) (files.map Runtime.node) = .ok order
  libs : List Image
  ordered : libs = ctx.localFiles (Runtime.ordered files order)
  exactOrder : (root::Runtime.ordered files order).map (·.dir.soname) = order
  compatible : libs.all fun d => d.src.library d.dir && !system main d.dir.soname &&
    Runtime.supported (ctx.hosts ++ root::libs) d
  requirements : satisfied main (ctx.hosts ++ root::libs) root
  separate : Runtime.separate (ctx.hosts ++ root::libs)
  batches : List (List Runtime.Cell)
  lowered : (root::libs).mapM (batch j main (ctx.hosts ++ root::libs) answer ctx) = .ok batches
  safe : Runtime.valid batches.flatten
  reserved : Runtime.protects (ctx.hosts ++ root::libs) batches.flatten

def witness {α : Type} (x : Except String α) : Except String {y : α // x = .ok y} :=
  match x with
  | .ok y => .ok ⟨y,rfl⟩
  | .error e => .error e

def require (p : Prop) [Decidable p] (e : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error e

def groupFrom (j : Object) (main : Option Nat) (root : Image) (answer : Ifunc.Returns)
    (files : List Image) (hf : j.libraries.mapM Mixed.image = .ok files) (ctx : Context) :
    Except String (Group j main root answer ctx) := do
  let ⟨order,hd⟩ ← witness (discover (rootNode main root) (files.map Runtime.node))
  let ordered := Runtime.ordered files order
  let libs := ctx.localFiles ordered
  let os := ctx.hosts ++ root::libs
  let ⟨ho⟩ ← require ((root::ordered).map (·.dir.soname) = order) "inconsistent object order"
  let ⟨hc⟩ ← require (libs.all fun d => d.src.library d.dir && !system main d.dir.soname &&
    Runtime.supported os d) "incompatible dependency"
  let ⟨hr⟩ ← require (satisfied main os root) "unmet version requirement"
  let ⟨hs⟩ ← require (Runtime.separate os) "overlapping images"
  let ⟨batches,hb⟩ ← witness ((root::libs).mapM (batch j main os answer ctx))
  let ⟨valid⟩ ← require (Runtime.valid batches.flatten) "overlapping relocation"
  let ⟨protectedSites⟩ ← require (Runtime.protects os batches.flatten) "overlapping reserved storage or protected lazy slot"
  return ⟨files,hf,order,hd,libs,rfl,ho,hc,hr,hs,batches,hb,valid,protectedSites⟩

def group (j : Object) (main : Option Nat) (root : Image) (answer : Ifunc.Returns) :
    Except String (Group j main root answer) := do
  let ⟨files,hf⟩ ← witness (j.libraries.mapM Mixed.image)
  groupFrom j main root answer files hf {}

def Fields (j : Job) (b : ByteArray) :=
  let m := (plan j).spots
  LinkLayout.Valid ⟨b.size,j.fields m ++ j.fixups.fields m,bytes b⟩

instance (j b) : Decidable (Fields j b) := by
  unfold Fields
  infer_instance

structure Checked (j : Job) (main : Option Nat) (b : ByteArray) where
  root : Image
  decoded : Mixed.image (j.root b) = .ok root
  present : (plan j).Present b
  publication : Published j b root
  resolvers : Resolver.Valid j b root
  startup : Startup j b root main
  protection : Protection.Matches j (plan j).spots b
  fields : Fields j b
  calls : Calls j (plan j).spots b
  frames : Frames.check j.ranges b true

def inspect (j : Job) (main : Option Nat) (b : ByteArray) : Except String (Checked j main b) := do
  let ⟨root,hd⟩ ← witness (Mixed.image (j.root b))
  let l := plan j
  let ⟨present⟩ ← require (l.Present b) "changed ELF field or payload"
  let ⟨pub⟩ ← require (Published j b root) "different dynamic publication"
  let ⟨rs⟩ ← require (Resolver.Valid j b root) "invalid resolver or IFUNC instruction"
  let ⟨entry⟩ ← require (Startup j b root main) "invalid application entry"
  let prot ← Protection.check j l.spots b
  let ⟨fields⟩ ← require (Fields j b) "invalid displacement"
  let ⟨calls⟩ ← require (Calls j l.spots b) "invalid PLT or unreachable call"
  let ⟨frames⟩ ← require (Frames.check j.ranges b true) "invalid unwind index"
  return ⟨root,hd,present,pub,rs,entry,prot.down,fields,calls,frames⟩

end LinkReference.Dynamic.Extended
