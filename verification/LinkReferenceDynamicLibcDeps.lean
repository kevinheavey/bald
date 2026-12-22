import LinkReferenceDynamicLibcInput

/-! The interpreter supplies the system ABI. Check the application DSOs
separately, in the order induced by the executable's actual dependencies.
No synthetic file or address stands in for a system library. -/
namespace LinkReference.Dynamic.Libc
open Relr.Dynamic

variable (rust : Option RustStd.Library)

def applicationNode (o : Dso) : Node :=
  ⟨o.dir.soname,o.dir.needed.filter (fun n => !system rust n)⟩

def supported (d : Dso) :=
  d.src.machine == 62 && d.src.library d.dir && !system rust d.dir.soname

def usable (os : List Dso) (d : Dso) :=
  Lazy.acceptable policy [] os d && bindNow os d

/-- The interpreter supplies system definitions. An optional import
with no direct provider can also be missing at run time. -/
def external (i : Import) := system rust i.provider || i.provider.isEmpty

/-- Resolve each application function or object in a direct dependency.
Require that the decoded import also selects it in the application scope. -/
def matchesProvider (o : Dso) (ds : List Dso) (row : Nat × Import) : Bool :=
  let (k,i) := row
  if external rust i then
    if rust.any (·.soname == i.provider) then rust.any (·.exports.contains i)
    else (start :: functions ++ Cxx.imports ++ unwindFunctions).contains i ||
      (i.provider.isEmpty && i.version.isNone && o.symbols[k+1]?.any fun s =>
        !s.defined && s.weak && s.name == i.name && s.versionName.isNone)
  else
    (i.kind == 1 || i.kind == 2) && (applicationNode rust o).needed.contains i.provider &&
    ds.any (fun d => (offers d).any (·.toImport == i)) &&
    o.symbols[k+1]?.any fun s =>
      !s.defined && !s.bindLocal && s.visibility == 0 &&
      s.name == i.name && s.versionName == i.version &&
      (search false (scopeOf (o::ds)) s).any fun w =>
        w.owner == i.provider && w.versionName == i.version

structure Application (j : Job) (o : Dso) where
  files : List Dso
  snapshots : files.map Dso.src = j.libraries
  compatible : files.all (supported rust)
  order : List Name
  discovery : discover (applicationNode rust o) (files.map Dso.node) = .ok order
  exactOrder : (o::orderedObjects files order).map (·.dir.soname) = order
  ready : (orderedObjects files order).all (usable (o::orderedObjects files order))
  bound : j.imports.indexed.all (matchesProvider rust o (orderedObjects files order))

def Application.libraries {std j o} (a : Application std j o) := orderedObjects a.files a.order

def checkApplication (j : Job) (o : Dso) : Except String (Application rust j o) := do
  let ⟨files,hf⟩ ← readAllWith readLazyObject j.libraries
  if compat : files.all (supported rust) then
    match h : discover (applicationNode rust o) (files.map Dso.node) with
    | .error e => throw e
    | .ok order =>
      let ds := orderedObjects files order
      if exactOrder : (o::ds).map (·.dir.soname) = order then
        if ready : ds.all (usable (o::ds)) then
          if bound : j.imports.indexed.all (matchesProvider rust o ds) then
            return ⟨files,hf,compat,order,h,exactOrder,ready,bound⟩
          throw "invalid application import"
        throw "unbound application dependency"
      throw "inconsistent application order"
  throw "reserved or incompatible application library"

end LinkReference.Dynamic.Libc
