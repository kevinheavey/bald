import DriverBaseIndex
import DriverPositiveExampleCommand
import DriverProductionObserveCalls

/-! The six input positions of the stripped PC32 job. Consume the decoded
bin and the assigned storage vector, including its empty last host.
Only the positive memory extents participate in the two sorted checks. -/
namespace LinkReference.Equivalence.DriverImageApart
open SystemLink.Meaning SystemLink.Stages DriverPositiveExample
open DriverBaseIndex
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev Bin := Nat → Nat → Option (Nat × Nat)
abbrev Hosts := List (Nat × Nat)

/-- Successful decoded lookups of DriverPcToPlaced.six, in physical ELF
section numbering. The relocation section at (0,2) has no atom. -/
def Six (read : Bin) : Prop :=
  read 0 1 = some (0,0) ∧ read 0 3 = some (1,0) ∧ read 0 4 = some (2,0) ∧
  read 1 1 = some (0,8) ∧ read 1 2 = some (1,1) ∧ read 1 3 = some (2,0)

/-- Storage sizes from storageSizes and the instance of Sited.apart
at storage indices 0 and 1. No comparison involving empty BSS. -/
structure Assigned (hs : Hosts) : Prop where
  text : hs[0]?.map Prod.snd = some 9
  data : hs[1]?.map Prod.snd = some 2
  bss : hs[2]?.map Prod.snd = some 0
  separate : ∀ x y, hs[0]? = some x → hs[1]? = some y →
    x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1

def rows (p : Selection) (read : Bin) (hs : Hosts) :=
  (List.range p.atoms.size).filterMap fun i => do
    let s := key p i
    let (host,offset) ← read s.1 s.2
    let h ← hs[host]?
    return (i,h.1 + offset)

def extent (p : Selection) (i : Nat) :=
  let d := Slots.source p p.atoms[i]!
  (d.size,d.align,d.zero)

private def Disjoint (p : Selection) (i j : Nat × Nat) :=
  let m := (extent p i.1).1
  let n := (extent p j.1).1
  m = 0 ∨ n = 0 ∨ i.2 + m ≤ j.2 ∨ j.2 + n ≤ i.2

private theorem check {c : Case} (pairs : c.present.Pairwise (Disjoint c.program))
    (keep : SystemLink.Contribution → Bool) :
    let spans := (c.present.filterMap fun (i,a) =>
      let d := c.data i
      if d.size != 0 && Case.whole d && keep d then some (a,d.size) else none)
    let sorted := spans.mergeSort fun s t => s.1 ≤ t.1
    (sorted.zip (sorted.drop 1)).all (fun (s,t) => s.1+s.2 ≤ t.1) = true := by
  refine follow (fun s mem => ?_) ?_
  · obtain ⟨⟨i,a⟩,_,e⟩ := List.mem_filterMap.mp mem
    simp only at e
    split at e
    · next ok => cases e; simp only [Bool.and_eq_true,bne_iff_ne] at ok; exact ok.1.1
    · cases e
  · rw [List.pairwise_filterMap]
    refine pairs.imp fun {i j} sep u hu v hv => ?_
    simp only at hu hv
    split at hu
    case isFalse => cases hu
    next a =>
    split at hv
    case isFalse => cases hv
    next b =>
    cases hu; cases hv
    simp only [Bool.and_eq_true,bne_iff_ne] at a b
    simp only [Disjoint,extent,← data_source c] at sep
    exact (sep.resolve_left a.1.1).resolve_left b.1.1

private theorem keys :
    (List.range PC.program.atoms.size).map (key PC.program) =
      [(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)] := by kernel_rfl

/-- In particular neither data byte needs padding and the two NOBITS
inputs have zero memory size, independently of file offsets. -/
theorem inputs :
    [0,1,2,3,4,5].map (extent PC.program) =
      [(8,1,false),(1,1,false),(0,1,true),(1,1,false),(1,1,false),(0,1,true)] := by
  kernel_rfl

private theorem positions {read : Bin} {hs : Hosts} (bin : Six read) (assigned : Assigned hs) :
    ∃ t d z, rows PC.program read hs = [(0,t),(1,d),(2,z),(3,t+8),(4,d+1),(5,z)] ∧
      (t + 9 ≤ d ∨ d + 2 ≤ t) := by
  obtain ⟨a,b,c,e,f,g⟩ := bin
  obtain ⟨⟨t,m⟩,ht,mt⟩ := Option.map_eq_some_iff.mp assigned.text
  obtain ⟨⟨d,n⟩,hd,nd⟩ := Option.map_eq_some_iff.mp assigned.data
  obtain ⟨⟨z,k⟩,hz,_⟩ := Option.map_eq_some_iff.mp assigned.bss
  refine ⟨t,d,z,?_,by have sep := assigned.separate _ _ ht hd; simp only at sep mt nd; omega⟩
  have eq := keys
  have range : List.range PC.program.atoms.size = [0,1,2,3,4,5] := by kernel_rfl
  rw [range] at eq
  simp only [List.map_cons,List.cons.injEq] at eq
  obtain ⟨u,v,w,x,y,q,_⟩ := eq
  simp [rows,range,u,v,w,x,y,q,a,b,c,e,f,g,ht,hd,hz]

/-- Addresses use memory coordinates even for NOBITS. Check alignment
using the contribution selected by Case.data, including code originals. -/
def Aligned (p : Selection) (xs : List (Nat × Nat)) : Prop :=
  ∀ r ∈ xs, r.2 % (extent p r.1).2.1 = 0

private theorem geometry {read : Bin} {hs : Hosts} (bin : Six read) (assigned : Assigned hs) :
    let xs := rows PC.program read hs
    Indexed PC.program xs ∧ Aligned PC.program xs ∧ xs.Pairwise (Disjoint PC.program) := by
  obtain ⟨t,d,z,eq,sep⟩ := positions bin assigned
  have sizes := inputs
  simp only [List.map_cons,List.cons.injEq] at sizes
  obtain ⟨a,b,c,e,f,g,_⟩ := sizes
  have count : PC.program.atoms.size = 6 := by kernel_rfl
  dsimp only
  rw [eq]
  refine ⟨⟨by rw [keys]; decide,?_,?_⟩,?_,?_⟩
  · simp only [List.map_cons,List.map_nil]; decide
  · simp [count]
  · simp [Aligned,a,b,c,e,f,g,Nat.mod_one]
  · simp [List.pairwise_cons,Disjoint,a,b,c,e,f,g] <;> omega

noncomputable def places (read : Bin) (hs : Hosts) (w : SystemLink.Meaning.Places) :=
  install PC.program (rows PC.program read hs) w

theorem fields {read : Bin} {hs : Hosts} (bin : Six read) (assigned : Assigned hs)
    (w : SystemLink.Meaning.Places) (f : File) :
    let c : Case := ⟨PC.program.grown [],places read hs w,f⟩
    c.listed = true ∧ c.apart = true ∧ Aligned c.program c.present := by
  have same : PC.program.grown [] = PC.program := by kernel_rfl
  rw [same]
  let c : Case := ⟨PC.program,places read hs w,f⟩
  obtain ⟨idx,align,pairs⟩ := geometry bin assigned
  have perm := coverage (c := c) idx (.refl _)
  have sep : c.present.Pairwise (Disjoint c.program) := by
    apply (perm.pairwise_iff (R := Disjoint c.program) ?_).mpr pairs
    intro i j h
    unfold Disjoint at h ⊢
    dsimp only at h ⊢
    omega
  exact ⟨listed (c := c) idx (.refl _),Bool.and_eq_true_iff.mpr
    ⟨check sep (fun d => !(d.zero && d.tls)),check sep (·.tls)⟩,
    fun r m => align r (perm.subset m)⟩

open DriverProductionObserve
variable {T : LinkRoutes.Types} {ε G P R D L : Type} {c : LinkRoutes.Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R D L}
  {p : DriverProductionObserve.Prepared c x us} {a : R} {d : D}

/-- Project the bin returned in the writer's round and the host storage
of the very layout passed to emit. No hypothesis about file contents
is needed to establish the two placement fields on every successful open. -/
theorem writer (o : DriverProductionObserve.Output r p a d) (decode : T.Bin → Bin) (storage : T.Addresses → Hosts)
    (bin : Six (decode o.plan.bin)) (assigned : Assigned (storage (r.addresses o.native)))
    (w : SystemLink.Meaning.Places) :
    let v := places (decode o.plan.bin) (storage o.plan.addresses) w
    r.checked d = .ok o.jobs.image ∧
    ∀ f, File.open o.jobs.image v.startup = .ok f →
      let k : Case := ⟨PC.program.grown [],v,f⟩
      k.listed = true ∧ k.apart = true ∧ Aligned k.program k.present := by
  rw [o.addresses] at assigned
  exact ⟨o.result,fun f _ => fields bin assigned w f⟩

#print axioms inputs
#print axioms fields
#print axioms writer
end LinkReference.Equivalence.DriverImageApart
