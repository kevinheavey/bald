import DynLinkInput
import DynRustNested

/-! Direct DSOs following extraction. Ordinary regular definitions
(including weak definitions) block dynamic demand. COMMON competes
with strong DSO data. GNU retains on pre-GC use and LLD checks the
live reference. Forced names bypass the relocation test. -/
namespace Relr.Dynamic.Demand
open Elf Flow.Input Select

structure Options where
  cmd : Link.Cmd
  sweep : Bool
  assigned : List NameBytes
  asNeeded : Bool

def mentions (o : Gc.UnitFile) (r : Section) (n : NameBytes) :=
  (List.range (r.size/24)).any fun i =>
    (o.symbols[(relAt o.b r i).sym]?).any fun s => s.name == n && s.bind == 1

def alive (os : List Gc.UnitFile) (p : Gc.Policy) (n : NameBytes) :=
  let live := Gc.mark (Gc.derive os p)
  os.any fun o => o.headers.any fun r =>
    r.kind == 4 && live.contains (Gc.node o.id r.info) && mentions o r n

theorem witness (os : List Gc.UnitFile) (p : Gc.Policy) (n : NameBytes) :
    alive os p n ↔ ∃ o ∈ os, ∃ r ∈ o.headers, r.kind = 4 ∧
      Gc.Reach (Gc.derive os p) (Gc.node o.id r.info) ∧
      ∃ i < r.size/24, ∃ s, o.symbols[(relAt o.b r i).sym]? = some s ∧
        s.name = n ∧ s.bind = 1 := by
  have elem (o : Gc.UnitFile) (i : Nat) :
      (o.symbols[i]?).any (fun s => s.name == n && s.bind == 1) ↔
      ∃ s, o.symbols[i]? = some s ∧ s.name = n ∧ s.bind = 1 := by
    cases o.symbols[i]? <;> simp
  simp [alive,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    (Gc.fixed _).2,mentions,List.mem_range,elem,and_assoc]

def external (c : Options) (os : List Gc.UnitFile) (n : NameBytes) :=
  !c.assigned.contains n && (Gc.lookup (Gc.defs os) n).isNone

def strong (s : Gc.Sym) :=
  s.bind == 1 && s.visibility == 0 && (s.shndx == 0 || s.shndx == 0xfff2)

def names (c : Options) (os : List Gc.UnitFile) :=
  let refs := os.bind fun o => (o.symbols.filter strong).map Gc.Sym.name
  (c.cmd.forced ++ refs.filter (fun n => !(c.cmd.lld && c.sweep) || alive os c.cmd.gc n)).filter
    (external c os)

def Wanted (c : Options) (os : List Gc.UnitFile) (n : NameBytes) : Prop :=
  (n ∈ c.cmd.forced ∨ ((∃ o ∈ os, ∃ s ∈ o.symbols, strong s ∧ s.name = n) ∧
    ((c.cmd.lld && c.sweep) = false ∨ alive os c.cmd.gc n))) ∧
  n ∉ c.assigned ∧ Gc.lookup (Gc.defs os) n = none

theorem demand (c : Options) (os : List Gc.UnitFile) (n : NameBytes) :
    n ∈ names c os ↔ Wanted c os n := by
  simp only [Wanted,names,external,List.mem_filter,List.mem_append,List.mem_bind,List.mem_map,
    Bool.or_eq_true,Bool.not_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,
    and_assoc,← exists_and_left]
  cases h : c.cmd.lld <;> simp [h]

def query (c : Options) (n : NameBytes) : Query := ⟨n,c.cmd.lld,true,0,none⟩

def marked (c : Options) (os : List Gc.UnitFile) (ds : List Library) :=
  ds.map (Select.mark ds ((names c os).map (query c)) c.asNeeded)

theorem use_iff (c : Options) (os : List Gc.UnitFile) (ds : List Library) (x : Library)
    (mode : c.asNeeded) :
    (Select.mark ds ((names c os).map (query c)) c.asNeeded x).used ↔
      ∃ n, Wanted c os n ∧ ∃ d s, d.id = x.id ∧ definition d n = some s ∧
        ∃ pre post, ds = pre ++ d :: post ∧ ∀ y ∈ pre, definition y n = none := by
  rw [mode,needed]
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hq
    exact ⟨n,(demand ..).mp hn,h⟩
  · rintro ⟨n,hn,h⟩
    exact ⟨_,List.mem_map_of_mem (query c) ((demand ..).mpr hn),h⟩

def scope (c : Options) (os : List Gc.UnitFile) (ds : List Library) :=
  retained (marked c os ds)

theorem selection (c : Options) (os : List Gc.UnitFile) (ds : List Library)
    (ids : (ds.map Library.id).Nodup) {src : Rust.Nested.Source}
    (p : Rust.Nested.Program src)
    (q : Query) (n : NameBytes) :
    Rust.Nested.select src (marked c os ds) q =
      some (metadata (scope c os ds) q) ∧
    (scope c os ds).find? (fun a => a.soname == n) =
      (marked c os ds).find? (fun a => a.used && a.soname == n) := by
  refine ⟨Rust.Nested.selected p _ ?_ q,first ..⟩
  unfold marked
  rw [List.map_map]
  exact ids

private theorem passed {test : Bool} {err : String} {x : Unit}
    (ok : need test err = .ok x) : test := by
  cases test
  · cases ok
  · rfl

def verify (c : Options) (x : Link.Input) (ds : List Library) (img : Mixed.Image) :
    Except String (List Gc.UnitFile) := do
  need (!c.cmd.lld || Link.agreement c.cmd x) "inconsistent archive membership"
  let os ← Link.units c.cmd x
  need (img.dir.needed == (scope c os ds).map Library.soname) "dependency order or use differs"
  pure os

theorem verified {c : Options} {x : Link.Input} {ds : List Library} {img : Mixed.Image}
    {os : List Gc.UnitFile} (ok : verify c x ds img = .ok os) :
    let a := Link.extract c.cmd x
    Archive.Trace c.cmd.policy (Archive.initial c.cmd.forced) x.candidates a.chosen a.rest a.state ∧
    (Link.population c.cmd x).Perm a.chosen ∧ Link.units c.cmd x = .ok os ∧
    img.dir.needed = (scope c os ds).map Library.soname ∧ img.dir.needed.Nodup ∧
    ∀ k ∈ img.dir.needed, ∃ d ∈ ds, d.soname = k ∧
      (c.asNeeded → ∃ n, Wanted c os n ∧ ∃ y s, y.id = d.id ∧ definition y n = some s ∧
        ∃ pre post, ds = pre ++ y :: post ∧ ∀ z ∈ pre, definition z n = none) := by
  unfold verify at ok
  obtain ⟨_,ha,ok⟩ := Dir.bound ok
  obtain ⟨fs,hf,ok⟩ := Dir.bound ok
  obtain ⟨_,hd,ok⟩ := Dir.bound ok
  cases ok
  have namesEq := (beq_iff_eq _ _).mp (passed hd)
  rw [namesEq]
  refine ⟨(Link.extraction ..).1,Link.population_perm _ _ (passed ha),hf,rfl,unique _,?_⟩
  intro k hk
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  have h : ((marked c os ds).find? (fun a => a.used && a.soname == w.soname)).isSome := by
    rw [← first]
    exact (List.find?_isSome _ _).mpr ⟨w,hw,by simp⟩
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨test,pre,post,order,_⟩ := List.find?_eq_some.mp hu
  have mem : u ∈ marked c os ds := by rw [order]; simp
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  simp only [Bool.and_eq_true,beq_iff_eq] at test
  exact ⟨d,hd,test.2,fun mode => (use_iff c os ds d mode).mp test.1⟩

end Relr.Dynamic.Demand
