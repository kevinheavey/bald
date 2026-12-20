import DynRuntimeElf
import DynLifetime

/-! Lift the cycle-aware scheduler to the absolute memory of a mixed load. -/
namespace Relr.Dynamic.Runtime
open Elf Mapping Store Relr.Dynamic.Mixed Lifetime

variable {cfg : Config} {root : Image} {files : List Image}

def code (o : Image) (a : Nat) :=
  o.src.bias ≤ a && a < 2^64 && permission o (a-o.src.bias) 1 0

def readHooks (g : Group cfg root files) (h : List Call) (startup : Bool)
    (o : Image) : Except String Lifecycle.Item := do
  let i ← callbacks o (g.mem h)
  need (i.hooks.pre.isEmpty || (startup && o.dir.soname == root.dir.soname))
    "preinit outside executable"
  need ((Lifecycle.events i).all fun a => g.os.any fun t => code t a)
    "nonexecutable runtime callback"
  return i

def lifetimePlan (g : Group cfg root files) (h : List Call) (startup : Bool) :
    Except String (List Lifecycle.Item) := do
  let xs ← g.os.mapM (readHooks g h startup)
  let some os := arrange ((root::files).map node) xs.length [] xs.reverse
    | throw "blocked runtime dependency"
  return os

def Words (o : Image) (m : File) (t size : Nat) (xs : List Nat) : Prop :=
  array o m t size = .ok xs ∧ ∀ i < xs.length,
    ∃ p, o.dir.ts.lookup t = some p ∧ o.dir.ts.lookup size = some (xs.length*8) ∧
      xs[i]? = some (peek 8 m (o.src.bias+p+8*i))

def PhysicalHooks (g : Group cfg root files) (h : List Call) (startup : Bool)
    (o : Image) (i : Lifecycle.Item) : Prop :=
  i.node = node o ∧
  (i.hooks.pre = [] ∨ (startup ∧ o.dir.soname = root.dir.soname)) ∧
  (∀ a ∈ Lifecycle.events i, ∃ t ∈ g.os, code t a) ∧
  Words o (g.mem h) 32 33 i.hooks.pre ∧
  ∃ init fini, Words o (g.mem h) 25 27 init ∧ Words o (g.mem h) 26 28 fini ∧
    i.hooks.init = (o.dir.ts.lookup 12).toList.map (o.src.bias + ·) ++ init ∧
    i.hooks.fini = fini.reverse ++ (o.dir.ts.lookup 13).toList.map (o.src.bias + ·)

private theorem checked {b : Bool} {s : String} {u : Unit} (ok : need b s = .ok u) : b := by
  cases b
  · cases ok
  · rfl

variable {g : Group cfg root files} {h : List Call} {startup : Bool}

theorem hooks_exact {o : Image} {i : Lifecycle.Item} (ok : readHooks g h startup o = .ok i) :
    PhysicalHooks g h startup o i := by
  unfold readHooks at ok
  obtain ⟨a,got,rest⟩ := Dir.bound ok
  obtain ⟨_,pre,rest⟩ := Dir.bound rest
  obtain ⟨_,exec,rest⟩ := Dir.bound rest
  cases rest
  unfold callbacks at got
  obtain ⟨ps,hp,rest⟩ := Dir.bound got
  obtain ⟨is,hi,rest⟩ := Dir.bound rest
  obtain ⟨fs,hf,rest⟩ := Dir.bound rest
  cases rest
  exact ⟨rfl,by simpa using checked pre,
    by simpa [List.all_eq_true,List.any_eq_true] using checked exec,
    ⟨hp,array_exact hp⟩,is,fs,⟨hi,array_exact hi⟩,⟨hf,array_exact hf⟩,rfl,rfl⟩

private theorem mapped_hooks {objs : List Image} {xs : List Lifecycle.Item}
    (ok : objs.mapM (readHooks g h startup) = .ok xs) :
    xs.map (fun i => i.node.soname) = objs.map (fun o => o.dir.soname) ∧
    ∀ i ∈ xs, ∃ o ∈ objs, PhysicalHooks g h startup o i := by
  induction objs generalizing xs with
  | nil => cases ok; simp
  | cons o os ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨i,first,rest⟩ := Dir.bound ok
    obtain ⟨ys,tail,e⟩ := Dir.bound rest
    cases e
    obtain ⟨labels,each⟩ := ih tail
    have source := hooks_exact first
    constructor
    · rw [List.map_cons,List.map_cons,labels,source.1]
      rfl
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hy
      · exact ⟨o,by simp,source⟩
      · obtain ⟨u,hu,eq⟩ := each _ hy
        exact ⟨u,List.mem_cons_of_mem _ hu,eq⟩

/-- Every reachable object occurs once. Within each object the hooks
come from its own dynamic tags and the specified post-relocation memory,
including any effects of the supplied binding history. -/
theorem lifetime_exact {os : List Lifecycle.Item} (ok : lifetimePlan g h startup = .ok os) :
    (os.map (fun i => i.node.soname)).Perm g.names ∧
    (os.map (fun i => i.node.soname)).Nodup ∧
    PrecedesOrCycle ((root::files).map node) [] os ∧
    (∀ k, k ∈ os.map (fun i => i.node.soname) ↔ Reach (node root) (files.map node) k) ∧
    ∀ i ∈ os, ∃ o ∈ g.os, PhysicalHooks g h startup o i := by
  unfold lifetimePlan at ok
  obtain ⟨xs,hx,rest⟩ := Dir.bound ok
  split at rest
  · rename_i os sorted
    cases rest
    obtain ⟨perm,prior⟩ := arrange_exact sorted
    have pm := perm.trans (List.reverse_perm _)
    obtain ⟨labels,each⟩ := mapped_hooks hx
    have result := pm.map (fun i => i.node.soname)
    rw [labels,g.exactOrder] at result
    have disc := discover_sound g.discovery
    exact ⟨result,result.nodup_iff.mpr disc.unique,prior,
      fun k => result.mem_iff.trans (disc.exact k),fun i hi => each _ (pm.mem_iff.mp hi)⟩
  · cases rest


/-- An entry in the handle catalog comes from a successful physical
load rooted at that handle's identity. -/
def Certified (c : Catalog) : Prop :=
  ∀ k os, c k = some os →
    ∃ cfg root files, ∃ g : Group cfg root files, ∃ h,
      root.dir.soname = k ∧ lifetimePlan g h false = .ok os

/-- At rest the initialized set is precisely the union of DT_NEEDED
closures of the open roots. Each witness includes its mixed load and
the callback words for the retained image. -/
theorem resident_exact {c : Catalog} {u : State} {ops : List Lifetime.Op} {es : List Lifetime.Event}
    (cert : Certified c) (ok : run c {} ops = some (u,es)) (empty : u.pending = [])
    (k : NameBytes) :
    k ∈ u.active ↔
      ∃ name ∈ u.handles, ∃ cfg root files, ∃ g : Group cfg root files, ∃ h os,
        c name = some os ∧ root.dir.soname = name ∧ lifetimePlan g h false = .ok os ∧
        Reach (node root) (files.map node) k ∧
        ∃ o ∈ g.os, ∃ i, i.node.soname = k ∧ PhysicalHooks g h false o i := by
  rw [(quiescent_exact ok empty).2 k]
  constructor
  · rintro ⟨name,hn,os,hc,i,hi,eq⟩
    obtain ⟨cfg,root,files,g,h,rootEq,planEq⟩ := cert name os hc
    obtain ⟨_,_,_,reach,physical⟩ := lifetime_exact planEq
    obtain ⟨o,ho,fromImage⟩ := physical _ hi
    exact ⟨name,hn,cfg,root,files,g,h,os,hc,rootEq,planEq,
      (reach k).mp (List.mem_map.mpr ⟨i,hi,eq⟩),o,ho,i,eq,fromImage⟩
  · rintro ⟨name,hn,_,_,_,_,_,os,hc,_,planEq,reach,_⟩
    obtain ⟨_,_,_,closure,_⟩ := lifetime_exact planEq
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp ((closure k).mpr reach)
    exact ⟨name,hn,os,hc,i,hi,eq⟩

end Relr.Dynamic.Runtime
