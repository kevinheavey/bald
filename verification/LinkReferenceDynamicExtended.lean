import LinkReferenceDynamicResolver
import LinkReferenceDynamicLibcObjects

/-! The ordinary reader models only eight-byte relocations. Use the
mixed reader for images with variable-sized reservations. -/
namespace LinkReference.Dynamic.Extended
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)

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

def external (j : Object) (main : Option Nat) (r : Record) :=
  r.index != 0 && (j.import_ r.index).any (fun i => system main i.provider)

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

end LinkReference.Dynamic.Extended
