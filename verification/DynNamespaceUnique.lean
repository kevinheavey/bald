import DynNamespaceGroup

/-! GNU unique definitions compete in ordinary lookup first. Only a
successful selection consults the namespace's unique table. A local
mapping with an unused definition must therefore remain unloadable. -/
namespace Relr.Dynamic.Namespace.Unique

abbrev Table := List Symbol

def find (rows : Table) (name : NameBytes) := rows.find? (·.name == name)

def insert (rows : Table) (s : Symbol) :=
  if (find rows s.name).isSome then rows else rows ++ [s]

def extend (rows more : Table) := more.foldl insert rows

def canonical (rows : Table) (s : Symbol) :=
  if s.unique then (find rows s.name).getD s else s

/-- Keep the original name and version predicates in a relocation
scope. Only the address and the provider dependency change. -/
def redirect (rows : Table) (s : Symbol) : Symbol :=
  let target := canonical rows s
  {s with owner := target.owner, addr := target.addr}

def scope (rows : Table) (symbols : List Symbol) :=
  if rows.isEmpty then symbols else symbols.map (redirect rows)

def targets (p : Lazy.Policy) (symbols : List Symbol) (o : Dso) :=
  (Lazy.initialRows p o).filterMap fun r => do
    let ref ← r.expr.ref
    guard (!ref.bindLocal && ref.visibility == 0)
    let winner ← search p.dynamicWeak symbols ref
    guard winner.unique
    return winner

/-- Test the selected row at each use, since naively inserting the
whole canonical provider in the search path can expose unrelated
local definitions, or change the version selected by a requester. -/
def Agrees (p : Lazy.Policy) (rows symbols : Table) (o : Dso) : Prop :=
  ∀ r ∈ Lazy.initialRows p o, ∀ ref ∈ r.expr.ref, ref.bindLocal = false → ref.visibility = 0 →
    search p.dynamicWeak (scope rows symbols) ref =
      (search p.dynamicWeak symbols ref).map (redirect rows)

instance (p rows symbols o) : Decidable (Agrees p rows symbols o) := by
  unfold Agrees
  infer_instance

theorem insert_find (rows : Table) (s : Symbol) (name : NameBytes) :
    find (insert rows s) name = (find rows name).or (if s.name = name then some s else none) := by
  unfold insert
  split
  · rename_i h
    by_cases eq : s.name = name
    · rw [← eq]
      cases found : find rows s.name <;> simp [found] at h ⊢
    · simp [eq]
  · simp [find,List.find?_append]

theorem extend_find (rows more : Table) (name : NameBytes) :
    find (extend rows more) name = (find rows name).or (find more name) := by
  induction more generalizing rows with
  | nil => simp [extend,find]
  | cons x xs ih =>
    change find (extend (insert rows x) xs) name = _
    rw [ih,insert_find]
    have cons : find (x::xs) name = if x.name = name then some x else find xs name := by
      by_cases h : x.name = name <;> simp [find,h]
    rw [cons]
    cases find rows name <;> split <;> rfl

theorem retained {rows : Table} {s : Symbol} {name : NameBytes}
    (hit : find rows name = some s) (more : Table) :
    find (extend rows more) name = some s := by rw [extend_find,hit]; rfl

theorem selected {rows symbols : Table} {p : Lazy.Policy} {o : Dso}
    (checked : Agrees p rows symbols o) {r : Request} (use : r ∈ Lazy.initialRows p o)
    {ref s t : Symbol} (req : r.expr.ref = some ref) (external : ref.bindLocal = false)
    (visible : ref.visibility = 0) (first : search p.dynamicWeak symbols ref = some s)
    (unique : s.unique) (hit : find rows s.name = some t) :
    resolveWith p.dynamicWeak (scope rows symbols) ref = some t.addr ∧
    provider p (scope rows symbols) ref = some t.owner := by
  have won := checked r use ref req external visible
  simp [resolveWith,provider,external,visible,won,first,redirect,canonical,unique,hit]

end Relr.Dynamic.Namespace.Unique
