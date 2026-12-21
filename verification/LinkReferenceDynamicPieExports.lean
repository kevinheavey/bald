import LinkReferenceDynamicObjects

/-! Visible definitions in a freestanding PIE can satisfy a request
from a startup library or interpose on one of its definitions. Neither
being the entry point nor residing beside a live definition is itself
a reason to export a name. -/
namespace LinkReference.Dynamic.Pie
open Relr.Dynamic

def visible (o : Mixed.Image) :=
  ((symbolsOf o.src o.dir o.ver o.raw).filter fun s =>
    !s.bindLocal && (!s.defined || publicRow s)).map (·.name)

def root (count : Nat) (ds : List Mixed.Image) : Node :=
  ⟨[],(ds.take count).map (·.dir.soname)⟩

def nodes (ds : List Mixed.Image) :=
  ds.map fun d => Node.mk d.dir.soname d.dir.needed

/-- Ignore unused snapshots, including discarded as-needed providers
that the selected graph never visits. -/
def demands (direct runtime : List ByteArray) : Except String (List Name) := do
  let ds ← (direct ++ runtime).mapM fun b => Mixed.image ⟨b,0,none⟩
  let live ← discover (root direct.length ds) (nodes ds)
  return ((ds.filter fun d => live.contains d.dir.soname).flatMap visible).eraseDups

def boundary (j : Job) :=
  j.exports.length - (j.copies.length + (j.copies.flatMap CopySlot.aliases).length)

/-- Calls to regular PIE definitions already bind locally. Keep the
complete COPY suffix in place after the selected regular exports so
that the primary rows still carry the right relocation indices. -/
def select (j : Job) (publish : Bool) (required : List Name) :=
  if j.startup.isNone || publish then j else
    let regular := j.exports.take (boundary j)
    let kept := regular.filter (fun e => required.contains e.name)
    let rest := regular.filter (fun e => !required.contains e.name)
    {j with
      exports := kept ++ j.exports.drop (boundary j)
      privateNames := j.privateNames ++ rest.map (·.name)}

def prepare (j : Job) (direct runtime : List ByteArray) (publish : Bool) : Except String Job := do
  if j.startup.isNone || publish then return j
  return select j publish (← demands direct runtime)

end LinkReference.Dynamic.Pie
