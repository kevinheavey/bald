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
def demands (direct runtime : List ByteArray) (scope : Scope := {}) :
    Except String (List Demand) := do
  let ds ← (direct ++ runtime).mapM fun b => Mixed.image ⟨b,0,none⟩
  let live ← discover (root direct.length ds) (nodes ds)
  let names := (ds.filter fun d => live.contains d.dir.soname).flatMap (visible scope.lld)
  return (names ++ scope.command).eraseDups

def requested (required : List Demand) (e : Export) := required.any (·.accepts e)

def boundary (j : Job) :=
  j.exports.length - (j.copies.length + (j.copies.flatMap CopySlot.aliases).length)

/-- Calls to regular PIE definitions already bind locally. Keep the
complete COPY suffix in place after the selected regular exports so
that the primary rows still carry the right relocation indices. -/
def select (j : Job) (publish : Bool) (required : List Demand) :=
  if j.startup.isNone || publish then j else
    let regular := j.exports.take (boundary j)
    let kept := regular.filter (fun e => requested required e)
    let rest := regular.filter (fun e => !requested required e)
    {j with
      exports := kept ++ j.exports.drop (boundary j)
      privateNames := j.privateNames ++ rest.map (·.name)}

/-- With no executable version script LLD publishes regular rows
without a version. COPY storage still carries its Verneed index. -/
def finish (j : Job) (lld : Bool) : Except String Job := do
  if j.startup.isNone || !lld then return j
  let regular := j.exports.take (boundary j)
  Relr.Elf.need (decide (regular.map (·.name)).Nodup) "ambiguous unversioned executable export"
  return {j with exports := regular.map (fun e => {e with version := none}) ++
    j.exports.drop (boundary j)}

def prepare (j : Job) (direct runtime : List ByteArray) (publish : Bool)
    (scope : Scope := {}) : Except String Job := do
  if j.startup.isNone || publish then return ← finish j scope.lld
  finish (select j publish (← demands direct runtime scope)) scope.lld

end LinkReference.Dynamic.Pie
