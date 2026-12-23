import LinkReferenceNames
import LinkAr
import LinkReferenceThin
import LinkReferenceWhole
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
    fromSymbol 0 0 s
  let refs := (globals.filter (·.sect == 0)).map fun s => Ref.mk (key s.name) (s.binding == 2)
  ⟨[],defs,[],some idx,[],[],[],refs,{}⟩

def decode (idx : Nat) (b : ByteArray) (_ : ReadMode) : ResultOf UnitFile := do
  let f ← readInfoAs 8 1 b
  need (f.symbols.all fun s => s.binding == 0 ||
    ([1,2,10].contains s.binding && !s.name.isEmpty &&
      (!isCommon s.sect || (s.binding == 1 && [1,5].contains s.kind && s.value > 0 &&
        maxAlignment % s.value == 0))))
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

/-- Keep the on-disk spelling in the archive index. Decode its base-257
digits only when constructing the lookup view for extraction. -/
def spellingOf (k : Nat) (tail : Name := []) : Name := bytesOfKey k tail

def symbolKey : Selection.Key → Nat
  | (n,none) => key n
  | (n,some v) => key (n ++ 64::v)

/-- A default alias answers a bare request in both archive formats.
GNU tries the exact version first and stops if it was already defined.
LLD indexes a lazy default only under the bare spelling. -/
def aliases (order : Selection.Order) (prior : Std.HashSet Nat) (d : Defn) : List Defn :=
  match (spellingOf d.key).splitOn 64 with
  | [n,[],v] =>
    let bare := {d with key := key n}
    let exactVersion := {d with key := symbolKey (n,some v)}
    match order with
    | .lld => [bare]
    | .gnu => if prior.contains exactVersion.key then [exactVersion] else [exactVersion,bare]
  | _ => [d]

def lookupView (order : Selection.Order) (prior : Std.HashSet Nat) (o : Object) :=
  {o with defs := o.defs.flatMap (aliases order prior)}

def indexedView (order : Selection.Order) (prior : Std.HashSet Nat) (m : Ar.Member) :=
  {m with object := lookupView order prior m.object}

/-- Startup asks for main even when the only input is an archive.
An explicit --rust-std is already in scope when scanning a staticlib.
This permits static user code with a shared allocation and panic runtime. -/
def environment (main : Bool) (abi : List Import) (libs : List Selection.Library) : Object :=
  let names := libs.reverse.flatMap (·.provides) ++ abi.flatMap (Selection.provided ·)
  let entry := if main then [Ref.mk (key (ascii "main")) false] else []
  let refs := (libs.reverse.flatMap (·.demands)).map (fun k => Ref.mk (symbolKey k) false)
  let defs := names.map fun n => Defn.mk (symbolKey n) 0 0 1 0 0 none
  ⟨[],defs,refs ++ entry,none,[],[],[],[],{}⟩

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
    | some o => drain mode n (live ++ [o]) (LinkResolve.remainder mode pool o)

def pull (mode : ArchiveMode) (live : List Object) (ms : List Ar.Member) :
    ResultOf (List ByteArray) :=
  ((drain mode ms.length live (ms.map Ar.Member.object)).drop live.length).mapM (materialize ms)

abbrev Files := List (Bool × InputFile)

def search (order : Selection.Order) (main : Bool) (abi : List Import)
    (files : Files) (pool : List Ar.Member) : ResultOf Files := do
  let inputs := files.filter fun (_,b) => number b.bytes 16 2 == 1
  let os ← inputs.indexed.mapM fun (i,(_,b)) => do
    return lookupView order {} (declarations i (← readInfoAs 8 1 b.bytes))
  let ds ← Selection.candidates order files none abi
  let env := environment main abi (Selection.selected ds)
  let regular := os ++ [env]
  let mode := match order with | .gnu => ArchiveMode.gnu | .lld => .lazy
  let chosen ← pull mode regular (pool.map (indexedView order (known regular)))
  return files ++ chosen.map (fun b => (false,InputFile.raw b))

inductive Argument where
  | file (asNeeded : Bool) (data : InputFile)
  | archive (lib : Archive)
  | whole (lib : Archive)
  | group (items : List Argument)

/-- The archives of a group, including those inside nested groups. -/
def Argument.libraries : Argument → List Archive
  | .file _ _ | .whole _ => []
  | .archive a => [a]
  | .group xs => xs.attach.flatMap fun ⟨x,_⟩ => x.libraries

structure Progress where
  live : Files := []
  pool : List Ar.Member := []

/-- Every pass over a group can create demands for an earlier member.
Stop after a pass which extracts nothing. -/
def repeatGroup (order : Selection.Order) (main : Bool) (abi : List Import)
    (pools : List (List Ar.Member)) : Nat → Files → ResultOf Files
  | 0, live => pure live
  | n+1, live => do
    let next ← pools.foldlM (search order main abi) live
    if next.length == live.length then return live
    repeatGroup order main abi pools n next

def Progress.add (order : Selection.Order) (main : Bool) (abi : List Import)
    (p : Progress) (arg : Argument) : ResultOf Progress := do
  match arg with
  | .file flag b =>
    -- In LLD mode the pool remains available to future references,
    -- but later files cannot supersede a pull already due here.
    let live ← if p.pool.isEmpty then pure p.live else search order main abi p.live p.pool
    return {p with live := live ++ [(flag,b)]}
  | .whole lib =>
    let live ← if p.pool.isEmpty then pure p.live else search order main abi p.live p.pool
    let files ← Whole.expand 0 [.archive lib] .runtime decode
    return {p with live := live ++ files.map (fun b => (false,InputFile.raw b))}
  | .archive lib =>
    let ms ← indexedMembers lib p.pool.length
    match order with
    | .gnu => return {p with live := ← search order main abi p.live ms}
    | .lld => return {p with pool := p.pool ++ ms}
  | .group xs =>
    let next ← xs.attach.foldlM (fun p ⟨x,_⟩ => p.add order main abi x) p
    if order matches .lld then return next
    let pools ← (Argument.group xs).libraries.mapM (indexedMembers · 0)
    return {next with
      live := ← repeatGroup order main abi pools ((pools.map List.length).sum+1) next.live}

def expand (order : Selection.Order) (main : Bool) (rust : Option ByteArray)
    (args : List Argument) : ResultOf Files := do
  let files := args.filterMap fun
    | .file flag b => some (flag,b)
    | _ => none
  if files.length == args.length then return files
  let abi := (← rust.mapM RustStd.read).toList.flatMap RustStd.Library.exports
  let p ← args.foldlM (Progress.add order main abi) {}
  if p.pool.isEmpty then return p.live
  search order main abi p.live p.pool

end LinkReference.Dynamic.Archives
