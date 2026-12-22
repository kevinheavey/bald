import LinkAr
import LinkReferenceThin
import LinkReferenceDynamicSelection
import LinkReferenceDynamicRustStd

/-! Indexed GNU, thin and BSD archives at a runtime link, including
rustc rlibs and staticlibs. Decode only symbol declarations during
selection. Extracted bodies take the same path as regular inputs. -/
namespace LinkReference.Dynamic.Archives
open Relr.Elf Relr.Elf.Objects LinkObjects LinkResolve

def declarations (idx : Nat) (f : FileInfo) : Object :=
  let globals := f.symbols.toList.filter fun s => s.binding != 0
  let defs := (globals.filter (·.sect != 0)).map fun s =>
    Defn.mk (key s.name) s.sect s.value s.binding s.size s.kind none
  let refs := (globals.filter (·.sect == 0)).map fun s => Ref.mk (key s.name) (s.binding == 2)
  ⟨[],defs,[],some idx,[],[],[],refs,{}⟩

def decode (idx : Nat) (b : ByteArray) (_ : ReadMode) : ResultOf UnitFile := do
  let f ← readInfoAs 8 1 b
  need (f.symbols.all fun s => s.binding == 0 ||
    ([1,2,10].contains s.binding && !s.name.isEmpty && !isCommon s.sect))
    "unsupported runtime archive symbol"
  return ⟨declarations idx f,[],[]⟩

def members (b : ByteArray) (base : Nat) : ResultOf (List Ar.Member) := do
  let (index,ms) ← Ar.read b base .runtime decode
  need (decide (index = Ar.expected ms)) "runtime archive index mismatch"
  return ms

/-- File slots are assigned in physical member order before extraction.
A thin header contributes one slot even for a nested archive member. -/
def indexedMembers (a : Archive) (base : Nat) : ResultOf (List Ar.Member) := do
  match a with
  | .regular b => members b base
  | .thin b fs => Thin.indexedMembers b fs base false .runtime decode
  | .bsd b => return (← Bsd.indexedMembers b base false .runtime decode).2

/-- Startup asks for main even when the only input is an archive.
An explicit --rust-std is already in scope when scanning a staticlib.
This permits static user code with a shared allocation and panic runtime. -/
def environment (main : Bool) (abi : List Import) (libs : List Selection.Library) :
    ResultOf Object := do
  let mut names := abi.map (·.name)
  let mut refs := if main then [Ref.mk (key (ascii "main")) false] else []
  for d in libs do
    names := (d.provides.filterMap fun (n,v) => if v.isNone then some n else none) ++ names
    let o ← Relr.Dynamic.Mixed.image ⟨d.file,0,none⟩
    let uses := o.raw.filter fun s => s.shndx == 0 && s.info/16 == 1
    refs := uses.map (fun s => Ref.mk (key s.name) false) ++ refs
  let defs := names.map fun n => Defn.mk (key n) 0 0 1 0 0 none
  return ⟨[],defs,refs,none,[],[],[],[],{}⟩

def extraction (mode : ArchiveMode) (live : List Object) (pool : List Ar.Member) : LinkResolve.Input :=
  ⟨live,pool.map Ar.Member.object,mode⟩

def materialize (ms : List Ar.Member) (o : Object) : ResultOf ByteArray := do
  let some i := o.fileSlot | throw "missing archive slot"
  let some m := ms[i]? | throw "bad archive slot"
  need (decide (m.object = o)) "wrong archive slot"
  return m.data

/-- Avoid searching thousands of already satisfied Rust definitions
for every member and every demand. Upgrade requests retain the full
resolver predicate. -/
def known (live : List Object) :=
  Std.HashSet.ofList ((live.flatMap Object.defs).map Defn.key)

def indexedTest (mode : ArchiveMode) (live : List Object) (defs : Std.HashSet Nat) :
    Demand × Object → Bool :=
  fun (d,o) =>
    if d.upgrade then eligible mode live (d,o)
    else !d.ref.weak && !defs.contains d.ref.key && provides d.ref.key o

def choose (mode : ArchiveMode) (live pool : List Object) : Option (Demand × Object) :=
  let ds := demands mode live
  let test := indexedTest mode live (known live)
  if mode == .lazy then ds.findSome? fun d =>
    (pool.find? fun o => test (d,o)).map (d, ·)
  else pool.findSome? fun o =>
    (ds.find? fun d => test (d,o)).map (·, o)

def drain (mode : ArchiveMode) : Nat → List Object → List Object → List Object
  | 0, live, _ => live
  | n+1, live, pool =>
    match (choose mode live pool).map Prod.snd with
    | none => live
    | some o => drain mode n (live ++ [o]) (pool.erase o)

def pull (mode : ArchiveMode) (live : List Object) (ms : List Ar.Member) :
    ResultOf (List ByteArray) :=
  ((drain mode ms.length live (ms.map Ar.Member.object)).drop live.length).mapM (materialize ms)

abbrev Files := List (Bool × ByteArray)

def search (order : Selection.Order) (main : Bool) (abi : List Import)
    (files : Files) (pool : List Ar.Member) : ResultOf Files := do
  let inputs := files.filter fun (_,b) => number b 16 2 == 1
  let os ← inputs.indexed.mapM fun (i,(_,b)) => do
    return declarations i (← readInfoAs 8 1 b)
  let ds ← Selection.candidates order files none abi
  let env ← environment main abi (Selection.selected ds)
  let mode := match order with | .gnu => ArchiveMode.gnu | .lld => .lazy
  let chosen ← pull mode (os ++ [env]) pool
  return files ++ chosen.map (false,·)

inductive Argument where
  | file (asNeeded : Bool) (data : ByteArray)
  | archive (lib : Archive)

def expand (order : Selection.Order) (main : Bool) (rust : Option ByteArray)
    (args : List Argument) : ResultOf Files := do
  let files := args.filterMap fun
    | .file flag b => some (flag,b)
    | .archive _ => none
  if files.length == args.length then return files
  let abi := (← rust.mapM RustStd.read).toList.flatMap RustStd.Library.exports
  let mut live := []
  let mut pool := []
  for arg in args do
    match arg with
    | .file flag b => live := live ++ [(flag,b)]
    | .archive lib =>
      let ms ← indexedMembers lib pool.length
      match order with
      | .gnu => live ← search order main abi live ms
      | .lld => pool := pool ++ ms
  if pool.isEmpty then return live
  search order main abi live pool

end LinkReference.Dynamic.Archives
