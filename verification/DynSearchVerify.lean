import DynSearch
import DynGroup

/-! An accepted namespace must select exactly the ordered dependency
edges used by version checks, symbol resolution and relocation. -/
namespace Relr.Dynamic.Search

def Opened.source (o : Opened) : Source := {o.file.src with pathName := some o.path}

variable {s : Space} {root : NameBytes}

def Plan.libraries (a : Plan s root) := a.run.last.loaded.tail.map Opened.source

structure Certified (s : Space) (root : NameBytes) (strict : Bool := true) (dw : Bool := false) where
  plan : Plan s root
  p : Program plan.entry.source plan.libraries dw
  policy : p.strict = strict
  exact : p.rewrites = plan.run.rewrites
  original : plan.run.last.loaded.map (fun o => (o.dir.soname,o.dir.needed)) =
    p.objects.map (fun o => (o.node.soname,o.node.needed))
  aligned : plan.run.rewrites =
    p.objects.map (fun o => (o.node.soname,(selectedNode p.rewrites o).needed))

def certify (s : Space) (root : NameBytes) (strict : Bool := true) (dw : Bool := false) :
    Except String (Certified s root strict dw) := do
  let a ← select s root
  match h : checkProgram a.entry.source a.libraries a.run.rewrites strict dw with
  | .error e => throw e
  | .ok p =>
    if identity : a.run.last.loaded.map (fun o => (o.dir.soname,o.dir.needed)) =
        p.objects.map (fun o => (o.node.soname,o.node.needed)) then
      if aligned : a.run.rewrites =
          p.objects.map (fun o => (o.node.soname,(selectedNode p.rewrites o).needed)) then
        return ⟨a,p,(checked_policy h).1,(checked_policy h).2,identity,aligned⟩
      else throw "path and dependency order differ"
    else throw "inconsistent path metadata"

private theorem uniqueOwner {os : List Dso}
    (h : (os.map fun o => o.node.soname).Nodup) {x y : Dso}
    (hx : x ∈ os) (hy : y ∈ os) (eq : x.node.soname = y.node.soname) : x = y := by
  induction os with
  | nil => contradiction
  | cons a os ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl|tx <;> rcases List.mem_cons.mp hy with rfl|ty
    · rfl
    · exact False.elim (miss (List.mem_map.mpr ⟨y,ty,eq.symm⟩))
    · exact False.elim (miss (List.mem_map.mpr ⟨x,tx,eq⟩))
    · exact ih tail tx ty

/-- Every selected canonical name at each actual DT_NEEDED ordinal has
a path decision justified by the process state at that request. -/
theorem verify_sound {strict dw : Bool} (c : Certified s root strict dw) :
    ∀ o ∈ c.p.objects, Linked strict c.p.rewrites c.p.objects o dw ∧
      ∀ (i : Nat) x, o.node.needed[i]? = some x →
        ∃ f ∈ c.plan.run.last.loaded, f.dir.soname = o.node.soname ∧
          (∃ g ∈ c.plan.run.last.loaded, g.dir.soname = canonical c.p.rewrites o x) ∧
          ∃ n before after, expand s f.path x = .ok n ∧
            Choice s f before n (canonical c.p.rewrites o x) after := by
  obtain ⟨graph,order,linked⟩ := program_sound c.p
  intro o ho
  refine ⟨by simpa only [c.policy] using linked o ho,?_⟩
  intro i x hx
  have hr : (o.node.soname,(selectedNode c.p.rewrites o).needed) ∈ c.plan.run.rewrites := by
    rw [c.aligned]
    exact List.mem_map.mpr ⟨o,ho,rfl⟩
  have hs : (selectedNode c.p.rewrites o).needed[i]? = some (canonical c.p.rewrites o x) := by
    simp [selectedNode,List.getElem?_map,hx]
  obtain ⟨f,hf,named,dep,y,n,b,a,hy,ex,ch⟩ := rewrite_sound c.plan.run.trace hr hs
  have occurs : (f.dir.soname,f.dir.needed) ∈
      c.p.objects.map (fun d => (d.node.soname,d.node.needed)) := by
    rw [← c.original]
    exact List.mem_map.mpr ⟨_,hf,rfl⟩
  obtain ⟨d,hd,same⟩ := List.mem_map.mp occurs
  obtain ⟨name,needed⟩ := Prod.mk.inj same
  have hu := graph.unique
  rw [← order] at hu
  have eq := uniqueOwner hu hd ho (name.trans named)
  subst d
  rw [← needed,hx] at hy
  cases hy
  exact ⟨f,hf,named,dep,n,b,a,ex,ch⟩

/-- No namespace shares an alias ledger, loaded objects or search paths
with a different namespace. An unavailable namespace fails closed. -/
abbrev Catalog := Nat → Option Space

def inNamespace (catalog : Catalog) (ns : Nat) (root : NameBytes) :
    Except String (List (Nat × Nat)) := do
  let some space := catalog ns | throw "unknown namespace"
  let c ← certify space root
  return c.plan.run.last.loaded.map fun o => o.file.key

theorem isolated {a b : Catalog} (ns : Nat) (same : a ns = b ns) (root : NameBytes) :
    inNamespace a ns root = inNamespace b ns root := by
  unfold inNamespace
  rw [same]

end Relr.Dynamic.Search
