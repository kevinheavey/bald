import LinkReferenceDynamicRttiImage

/-! A C++ class handler needs a public path and an unambiguous
subobject. Inaccessible paths still count for ambiguity. A virtual
edge resets the enclosing identity, so two paths can denote one
subobject even when their accessibility differs. -/
namespace LinkReference.Dynamic.Rtti

structure Candidate where
  target : BaseId
  visible : Bool
  hops : List (Entry × Nat)

def Candidate.prepend (d : Entry) (i : Nat) (a : Base) (c : Candidate) : Candidate :=
  ⟨c.target,a.isPublic && c.visible,(d,i)::c.hops⟩

def descriptor (ds : List Entry) (id : BaseId) := ds.find? (·.name == id.name)

/-- Collect paths before testing accessibility. Failure to read the
whole graph is distinct from a well-formed graph with no match. -/
def paths (ds : List Entry) : Nat → BaseId → Option (List Candidate)
  | 0, _ => none
  | n+1, id => do
    let d ← descriptor ds id
    let children ← d.parents.indexed.mapM fun (i,a) => do
      let rest ← paths ds n (id.via a)
      return rest.map (Candidate.prepend d i a)
    return ⟨id,true,[]⟩ :: children.flatten

def selectBase (cs : List Candidate) (name : Name) : Option Candidate := do
  let matchesType := cs.filter (·.target.name == name)
  let c ← matchesType.find? Candidate.visible
  guard (matchesType.all (·.target == c.target))
  return c

def conversion (ds : List Entry) (src target : Name) : Option (Option Candidate) := do
  let cs ← paths ds ds.length ⟨src,[]⟩
  return selectBase cs target

end LinkReference.Dynamic.Rtti
