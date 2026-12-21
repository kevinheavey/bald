import LinkComdatOwners
import LinkComdatSelect

/-! Each shard sees a stable subsequence of the selected objects.
Its losing groups can be reordered by file before the masks are
filled. Only the union of the marked members matters. -/
open Aeneas Aeneas.Std Result LinkObjects LinkResolve
namespace LinkReference.Comdat
set_option maxHeartbeats 3000000

structure Routing where
  keys : Keys
  count : Nat
  order : Nat → List Group → List Group

structure Compatible (p : Routing) (gs : List Group) : Prop where
  distinct : LinkComdat.Distinct (project p.keys) (gs.map Group.signature)
  covered : ∀ g ∈ gs, (p.keys g.signature).shard < p.count
  perm : ∀ sh, ∀ rows, (p.order sh rows).Perm rows

private theorem painted {r : Request} {t : Masks} (fit : Sized r t)
    (gs : List Group) (valid : ∀ g ∈ gs, Valid r g) :
    ∃ u, gs.foldlM (add r) t = ok u ∧ Sized r u ∧
      ∀ id, lost u id ↔ lost t id ∨ id ∈ gs.flatMap Group.sections := by
  induction gs generalizing t with
  | nil => exact ⟨t,rfl,fit,by simp⟩
  | cons g gs ih =>
    obtain ⟨u,run,len,mask⟩ := added fit (valid g List.mem_cons_self)
    obtain ⟨v,rest,sized,view⟩ := ih len (fun x m => valid x (List.mem_cons_of_mem _ m))
    refine ⟨v,?_,sized,?_⟩
    · rw [List.foldlM_cons,run,bind_tc_ok,rest]
    intro id
    rw [view,mask,List.flatMap_cons,List.mem_append,or_assoc]

def shard (r : Request) (p : Routing) (gs : List Group) (t : Masks) (sh : Nat) : Result Masks := do
  let groups ← choose p.keys [] (LinkComdat.stream (project p.keys) gs sh)
  (p.order sh groups).foldlM (add r) t

theorem per_shard {r : Request} {t : Masks} (fit : Sized r t)
    {p : Routing} {gs : List Group} (route : Compatible p gs)
    (rows : ∀ g ∈ gs, Valid r g) (sh : Nat) :
    ∃ u, shard r p gs t sh = ok u ∧ Sized r u ∧
      ∀ id, lost u id ↔ lost t id ∨ id ∈ LinkComdat.losing (project p.keys) gs sh := by
  obtain ⟨zs,run,sub,eq⟩ := chosen p.keys [] (LinkComdat.stream (project p.keys) gs sh)
  have valid : ∀ g ∈ p.order sh zs, Valid r g := by
    intro g m
    exact rows g (List.mem_filter.mp (sub ((route.perm sh zs).mem_iff.mp m))).1
  obtain ⟨u,call,size,view⟩ := painted fit _ valid
  refine ⟨u,by rw [shard,run,bind_ok,call],size,?_⟩
  intro id
  have same : zs.flatMap Group.sections = LinkComdat.losing (project p.keys) gs sh := eq
  rw [view,← same]
  simp only [List.mem_flatMap,(route.perm sh zs).mem_iff]

theorem combined {r : Request} {t : Masks} (fit : Sized r t)
    {p : Routing} {gs : List Group} (route : Compatible p gs)
    (rows : ∀ g ∈ gs, Valid r g) (shards : List Nat) :
    ∃ u, shards.foldlM (shard r p gs) t = ok u ∧ Sized r u ∧
      ∀ id, lost u id ↔ lost t id ∨ ∃ sh ∈ shards, id ∈ LinkComdat.losing (project p.keys) gs sh := by
  induction shards generalizing t with
  | nil => exact ⟨t,rfl,fit,by simp⟩
  | cons sh rest ih =>
    obtain ⟨u,run,next,bits⟩ := per_shard fit route rows sh
    obtain ⟨v,call,len,view⟩ := ih next
    refine ⟨v,?_,len,?_⟩
    · rw [List.foldlM_cons,run,bind_tc_ok,call]
    intro id
    rw [view,bits,or_assoc]
    simp

private theorem covers {p : Routing} {gs : List Group} (route : Compatible p gs) (id : Nat) :
    (∃ sh ∈ List.range p.count, id ∈ LinkComdat.losing (project p.keys) gs sh) ↔
      id ∈ losers [] gs := by
  rw [losers_exact,← LinkComdat.losing_union _ gs route.distinct]
  constructor
  · rintro ⟨sh,_,m⟩
    exact ⟨sh,m⟩
  · rintro ⟨sh,m⟩
    refine ⟨sh,List.mem_range.mpr ?_,m⟩
    cases parts : LinkComdat.stream (project p.keys) gs sh with
    | nil => simp [LinkComdat.losing,parts,LinkComdat.scan] at m
    | cons g rest =>
      have hit : g ∈ LinkComdat.stream (project p.keys) gs sh := by simp [parts]
      obtain ⟨mem,routed⟩ := List.mem_filter.mp hit
      rw [← beq_iff_eq.mp routed]
      exact route.covered g mem

def routed (r : Request) (p : Routing) (os : List Object) : Result (List Defn) := do
  let t ← (List.range p.count).foldlM (shard r p (os.flatMap Object.groups)) (fun _ => none)
  ok ((os.flatMap Object.defs).filter fun d => !(lost t d.sectionId))

theorem routed_ok {r : Request} {j : Job} (ready : prepare r = .ok j) (host : Binding.InMemory r)
    {p : Routing} (route : Compatible p ((select j.source.input).flatMap Object.groups)) :
    routed r p (select j.source.input) = ok (unmasked j.source.input) := by
  have init : Sized r (fun _ => none) := by simp [Sized]
  obtain ⟨t,run,_,view⟩ := combined init route (fun _ m => valid ready host m) (List.range p.count)
  have agrees (id : Nat) : lost t id = (discarded j.source.input).contains id := by
    apply Bool.eq_iff_iff.mpr
    rw [view,covers route]
    simp [lost,discarded]
  simp only [routed,run,bind_ok,agrees,unmasked]

end LinkReference.Comdat
