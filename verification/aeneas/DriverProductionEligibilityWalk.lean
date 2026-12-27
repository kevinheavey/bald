import DriverBindOrdinary
import ShardWalk
import OrderedNames

/-! A direct input declaration and the definition that answers it. The
reference and the shard can use different global numbers. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverProductionEligibility
open LinkReference.Equivalence
open DriverBindOrdinary DriverStrongHome DriverTwicePair
open SystemLink SystemLink.Meaning SystemLink.Stages
open bald_resolve_assign (At)
open bald_resolve_walk (Steps Holds Visit)

variable {o : SystemLink.Options} {inputs : List Input} {named : List Nat}
  {c : Choosing} {p : Selection} {n : String}

/-- No liveness restriction. A declaration with only discarded uses still
counts. The ordinary file hypotheses exclude STB_WEAK. -/
def Declaration (c : Choosing) (n : String) : Prop :=
  ∃ i j : Nat, i < c.files.size ∧ j < c.files[i]!.symbols.size ∧
    c.files[i]!.symbols[j]!.binding = 1 ∧
    c.files[i]!.symbols[j]!.location = .undefined ∧
    referenceName c.files[i]!.symbols[j]!.name = n

/-- Recover a selected key and a bound home without needing a retained
relocation. This includes genuinely unused declarations. -/
theorem selected (success : Success o inputs named c p) (order : DirectOrder c)
    (decl : Declaration c n) (provider : Provided c n) :
    ∃ k f j, p.link.name k = n ∧ Bound p (binding c.files) k ∧
      Chosen.home p k = (binding c.files).read (f,j) ∧
      (walk false (direct c) n).winner = some (f,j) := by
  obtain ⟨i,j,hi,hj,bind,undef,rfl⟩ := decl
  obtain ⟨free,f,s,strong⟩ := provider
  have file : c.files[i]! ∈ c.files := by
    rw [getElem!_pos c.files i hi]
    exact Array.getElem_mem hi
  have pos := ((success.plain.files _ file).ordinary j hj (by simp [bind])).1
  obtain ⟨k,_,has⟩ := number (request o) order hi pos hj bind undef
  obtain ⟨g,row,spelt⟩ := (selection success.opts success.search success.run success.size).has _ _ has
  have global : p.link.isGlobal k = true := by
    simpa [Linkage.isGlobal] using (Array.getElem?_eq_some_iff.mp row).1
  have spelling : p.link.name k = referenceName c.files[i]!.symbols[j]!.name := by
    simp [Linkage.name,global,getElem!_def,row,spelt]
  rw [← spelling] at free strong
  obtain ⟨_,_,winner,_,_,_,bound,home⟩ := success.resolve global free strong
  exact ⟨k,f,s,spelling,bound,home,by rw [← spelling]; exact winner⟩

section
open bald_resolve_walk
variable {ρ : Type} [bald_resolve_walk.Foreign ρ]

/-- A non-discarded definition suffices even when weak, tentative, or
displaced later. This only needs the steps returned by walk_exact. -/
theorem ranked {files many os choice clash} {g : bald_resolve_walk.bald_resolve_types.Global (σ := ρ)}
    (steps : Steps files many os choice clash) (holds : Holds g choice)
    {v : Visit ρ} (mem : v ∈ os) (live : v.live = true) : g.rank ≠ 0#u8 := by
  have positive : choice.rank ≠ 0 := by
    clear holds
    induction steps with
    | nil => cases mem
    | @snoc os x c next hit clash _ step ih =>
      cases step with
      | keep skip =>
        rcases List.mem_append.mp mem with old | last
        · exact ih old
        obtain rfl := List.mem_singleton.mp last
        rcases skip with h | h <;> simp [Visit.live,h] at live
      | tentative =>
        unfold allot
        split <;> simp_all
      | definition =>
        unfold define
        split <;> split_ifs <;> simp_all
  intro zero
  rcases holds.2 with ⟨eq,_⟩ | ⟨_,one,_⟩
  · rw [zero] at eq
    exact positive eq.symm
  · rw [zero] at one
    contradiction

end

variable {α ρ : Type} [bald_resolve_assign.Foreign α] [bald_resolve_walk.Foreign ρ]
  {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := α) → List Nat → Option Nat}
  {shards : bald_resolve_assign.bald_resolve_names.NameIndex (σ := α)}
  {gs : List (bald_resolve_assign.bald_resolve_types.Global (σ := α))}

open bald_resolve_walk (Inputs Contents Settles places symbolsOf)

/-- The input and table views of walk_exact, indexed by shard. -/
structure Walks (ρ : Type) [bald_resolve_walk.Foreign ρ] where
  objects : Inputs (σ := ρ)
  on : Nat → Contents
  shown : Nat → Nat → Option (bald_resolve_walk.bald_resolve_types.Global (σ := ρ))
  base : Nat → Nat

/-- Interface to translated offers and merge_mid. Each winning file/symbol
must occur as a live visit in the right shard. The walk result is exactly
the per-name conclusion of walk_exact. Merge copies ranks by position.
No final rank value or Rust winner is an assumption. -/
structure OffersAt (w : Walks ρ) (c : Choosing) (encode : String → List Nat)
    (look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := α) → List Nat → Option Nat)
    (shards : bald_resolve_assign.bald_resolve_names.NameIndex (σ := α))
    (gs : List (bald_resolve_assign.bald_resolve_types.Global (σ := α))) : Prop where
  walks : ∀ sh, ∃ ids, ∀ i, Settles w.objects (w.on sh) (w.shown sh)
    (places (w.on sh) w.objects.files.val.length) ids i
  merge : ∀ sh i g, w.shown sh i = some g →
    ∃ a, gs[w.base sh + i]? = some a ∧ a.rank = g.rank
  visit : ∀ n f j, (walk false (direct c) n).winner = some (f,j) →
    ∃ sh i, ∃ v : Visit ρ, look shards (encode n) = some (w.base sh + i) ∧
      v ∈ symbolsOf w.objects (w.on sh) (places (w.on sh) w.objects.files.val.length) i ∧
      v.live = true ∧ (show Std.U32 from v.source.file).val = f ∧
      (show Std.U32 from v.source.sym).val = j

theorem offered {encode} {w : Walks ρ} (offers : OffersAt w c encode look shards gs)
    {f j} (win : (walk false (direct c) n).winner = some (f,j)) :
    ∃ a, At look shards gs (encode n) = some a ∧ a.rank ≠ 0#u8 := by
  obtain ⟨sh,i,v,lookup,mem,live,_⟩ := offers.visit n f j win
  obtain ⟨_,all⟩ := offers.walks sh
  rcases all i with ⟨absent,_⟩ | ⟨g,_,_,shown,holds,steps,_⟩
  · obtain ⟨q,hit,_⟩ := List.mem_filterMap.mp mem
    obtain ⟨inside,eq⟩ := List.mem_filter.mp hit
    exact (absent q inside (beq_iff_eq.mp eq)).elim
  · obtain ⟨a,row,copy⟩ := offers.merge sh i g shown
    exact ⟨a,by rw [At,lookup]; exact row,by rw [copy]; exact ranked steps holds mem live⟩

#print axioms selected
#print axioms ranked
#print axioms offered
end bald_undefined_diagnose.DriverProductionEligibility
