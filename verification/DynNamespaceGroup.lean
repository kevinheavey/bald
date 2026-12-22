import DynNamespaceSlots
import DynLookup

/-! The inventory fixes a single ELF file and model bias per SONAME.
A library only enters a search list when it is reachable from that
group's root. Hash order is local to each physical image. -/
namespace Relr.Dynamic.Namespace
open Elf

structure Settings where
  dynamicWeak : Bool := false
  strict : Bool := false
  bindNot : Bool := false
  bindNow : Bool := false

def Settings.policy (config : Settings) (now : Bool) : Lazy.Policy :=
  ⟨now || config.bindNow,config.dynamicWeak,config.strict⟩

structure Catalog where
  id : Nat
  files : List Dso
  config : Settings
  unique : (files.map (·.node.soname)).Nodup
  compatible : ∀ o ∈ files, o.src.machine = 62 ∧ o.src.elfType = 3 ∧ o.node.soname ≠ []

def catalog (inputs : List Source) (config : Settings) (id : Nat := 0) :
    Except String {c : Catalog // c.files.map Dso.src = inputs ∧ c.config = config ∧ c.id = id} := do
  let ⟨files,read⟩ ← readAllWith readLazyObject inputs
  if names : (files.map (·.node.soname)).Nodup then
    if kinds : ∀ o ∈ files, o.src.machine = 62 ∧ o.src.elfType = 3 ∧ o.node.soname ≠ [] then
      return ⟨⟨id,files,config,names,kinds⟩,read,rfl,rfl⟩
    throw "expected named x86-64 shared objects"
  throw "ambiguous SONAME"

def Catalog.objects (c : Catalog) (names : Names) := orderedObjects c.files names

def Catalog.symbols (c : Catalog) (names : Names) := scopeOf (c.objects names)

def Catalog.others (c : Catalog) (root : Dso) :=
  (c.files.filter (·.node.soname != root.node.soname)).map Dso.node

structure Group (c : Catalog) where
  root : Dso
  present : root ∈ c.files
  order : Names
  discovered : discover root.node (c.others root) = .ok order
  loaded : (c.objects order).map (·.node.soname) = order
  direct : Bool

variable {c : Catalog}

def Group.key (g : Group c) := g.root.node.soname

def group (c : Catalog) (key : NameBytes) : Except String {g : Group c // g.key = key} := do
  match found : c.files.find? (·.node.soname == key) with
  | none => throw "missing group root"
  | some o =>
    match disc : discover o.node (c.others o) with
    | .error e => throw e
    | .ok order =>
      if ok : (c.objects order).map (·.node.soname) = order then
        return ⟨⟨o,List.mem_of_find?_eq_some found,order,disc,ok,false⟩,by
          have h := List.find?_some found
          exact eq_of_beq h⟩
      throw "inconsistent group order"

theorem Group.exact (g : Group c) : Discovery g.root.node (c.others g.root) g.order :=
  discover_sound g.discovered

theorem Group.contains (g : Group c) : g.key ∈ g.order :=
  (g.exact.exact _).mpr .start

/-- When a dependency outlives a loading group, glibc can reuse
its immediate DT_NEEDED array as a search list. All transitive
dependencies remain mapped, even when absent from that list. -/
def Group.replacement (g : Group c) := {g with direct := true}

def Group.search (g : Group c) :=
  if g.direct then (g.key :: g.root.node.needed).eraseDups else g.order

def Group.Visible (g : Group c) (k : NameBytes) :=
  Reach g.root.node (c.others g.root) k ∧
    (g.direct → k = g.key ∨ k ∈ g.root.node.needed)

theorem Group.visible (g : Group c) (k : NameBytes) : k ∈ g.search ↔ g.Visible k := by
  cases mode : g.direct
  · simp [search,Visible,mode,g.exact.exact]
  simp [search,Visible,mode]
  rintro (rfl|needed)
  · exact .start
  exact .edge (n := g.root.node) (by simp) .start needed

theorem Group.subset (g : Group c) : g.search ⊆ g.order :=
  fun k mem => (g.exact.exact k).mpr ((g.visible k).mp mem).1

theorem Group.self (g : Group c) : g.key ∈ g.search :=
  (g.visible _).mpr ⟨.start,fun _ => .inl rfl⟩

theorem Catalog.inScope (c : Catalog) {keys : Names} {o : Dso} :
    o ∈ c.objects keys ↔ o ∈ c.files ∧ o.node.soname ∈ keys := by
  simp [Catalog.objects,orderedObjects,and_comm]

theorem Catalog.uniqueObject {a b : Dso} (x : a ∈ c.files) (y : b ∈ c.files)
    (eq : a.node.soname = b.node.soname) : a = b := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp x
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp y
  have a' : (c.files.map (·.node.soname))[i]? = some a.node.soname := by simp [hi]
  have eq' : i = j := (List.Nodup.getElem?_inj
    (List.getElem?_eq_some_iff.mp a').choose c.unique).mp (by simp [hi,hj,eq])
  subst j
  exact Option.some.inj (hi.symm.trans hj)

/-- The supplier of a new pin comes from the active names, and the
selected row occurs in every applicable physical hash lookup. -/
theorem Catalog.providerAt (c : Catalog) {names : Names} {ref : Symbol} {key : NameBytes}
    {p : Lazy.Policy} (hit : provider p (c.symbols names) ref = some key) :
    key ∈ names ∧ ∃ o ∈ c.files, o.node.soname = key ∧ ∃ i s,
      o.symbols[i]? = some s ∧ SelectedWith p.dynamicWeak (c.symbols names) ref s ∧
      ∃ ts, HashIndex.decode o.src.bytes o.dir.ss o.dir.ts = .ok (o.raw.length,ts) ∧
        ts ≠ [] ∧ ∀ t ∈ ts, i ∈ t.candidates (o.raw.map DynSym.name)
          (publicIndices o.symbols) ref.name := by
  obtain ⟨_,_,s,won,owner⟩ := chosen.mp hit
  obtain ⟨o,ho,i,hi,table⟩ := winner_indexed_with won
  obtain ⟨file,inNames⟩ := c.inScope.mp ho
  have same : o.node.soname = s.owner := by
    rw [Dso.symbols,symbolsOf,List.getElem?_map] at hi
    obtain ⟨⟨_,sym⟩,_,rfl⟩ := Option.map_eq_some_iff.mp hi
    rfl
  rw [← owner,← same]
  exact ⟨inNames,o,file,rfl,i,s,hi,won,table⟩

end Relr.Dynamic.Namespace
