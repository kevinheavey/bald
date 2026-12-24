import LinkReferenceDynamicObjects

/-! Visible definitions in a freestanding PIE can satisfy a request
from a startup library or interpose on one of its definitions. Neither
being the entry point nor residing beside a live definition is itself
a reason to export a name. -/
namespace LinkReference.Dynamic.Pie
open Relr.Dynamic

structure Demand where
  name : Name
  version : Option Name
  allowDefault : Bool
  deriving DecidableEq

def Demand.accepts (d : Demand) (e : Export) :=
  d.name == e.name && match d.version with
    | none => !e.nondefault
    | some v => (d.allowDefault || e.nondefault) && e.version.any (·.name == v)

/-- GNU enters a DSO's default definition under its base name.
LLD also records the exact alias. Only GNU folds an explicit demand
into a default executable definition. -/
def mentions (lld : Bool) (s : Relr.Dynamic.Symbol) : List Demand :=
  if s.defined && !s.hiddenVersion then
    ⟨s.name,none,true⟩ :: (if lld then s.versionName.toList.map (⟨s.name,some ·,false⟩) else [])
  else [⟨s.name,s.versionName,!lld⟩]

def visible (lld : Bool) (o : Mixed.Image) :=
  ((symbolsOf o.src o.dir o.ver o.raw).filter fun s =>
    !s.bindLocal && (!s.defined || publicRow s)).flatMap (mentions lld)

structure Scope where
  lld : Bool := false
  -- LLD records names even for a command-line DSO dropped by --as-needed.
  command : List Demand := []

def root (count : Nat) (ds : List Mixed.Image) : Node :=
  ⟨[],(ds.take count).map (·.dir.soname)⟩

def nodes (ds : List Mixed.Image) :=
  ds.map fun d => Node.mk d.dir.soname d.dir.needed

/-- Ignore unused snapshots, including discarded as-needed providers
that the selected graph never visits. -/
def demands (direct runtime : List InputFile) (scope : Scope := {}) :
    Except String (List Demand) := do
  let ds ← (direct ++ runtime).mapM fun b => Mixed.image b.source
  let live ← discover (root direct.length ds) (nodes ds)
  let names := (ds.filter fun d => live.contains d.dir.soname).flatMap (visible scope.lld)
  return (names ++ scope.command).eraseDups

def requested (required : List Demand) (e : Export) := required.any (·.accepts e)

end LinkReference.Dynamic.Pie
