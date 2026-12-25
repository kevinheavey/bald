import BindJoined

/-! Section GC can start with the table that the walk leaves. The steps after the walk then change neither the number of a global nor the
section that defines it, if no name that they bind themselves is defined in a section. The driver starts early only without --defsym,
and only if no section defines one of the bounds (`defines_no_bounds`). So [the edges are the same](SameTargets.lean) in both tables. -/
open Aeneas Aeneas.Std Result
namespace BindFinish
open bald_resolve_assign (Settled Tabled Three latest)
variable {σ ρ : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ]
  {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}

/-- The symbol of a file whose section holds the definition. -/
def placedAt : Assign.Definition → Option (Nat × Nat)
  | .Section s => some (s.file.val,s.sym.val)
  | _ => none

/-- No input section defines a name of --defsym, or one of GNU ld's bounds if it defines them. -/
def Unbound (spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat) (bounds : Bool) (xs : List (List Nat × Std.U64))
    (gs : List (Assign.Global (σ := σ))) : Prop :=
  ∀ g ∈ gs, (placedAt g.def).isSome → latest xs (spell g.name) = none ∧ (bounds = true → ¬Three (spell g.name))

/-- A global that a section defines has a rank after the walk. -/
theorem Joined.ranked {read base} {shown : Nat → Nat → Option (Walk.Global (σ := ρ))} {gs : List (Assign.Global (σ := σ))}
    (joined : Joined spell read base shown gs)
    (kinds : ∀ s n h, shown s n = some h → ∃ (c : bald_resolve_walk.Choice) (os : List (bald_resolve_walk.Visit ρ)),
      bald_resolve_walk.Holds h c ∧ bald_resolve_walk.Kind os c) : ∀ g ∈ gs, (placedAt g.def).isSome → g.rank ≠ 0#u8 := by
  intro g mem some_ zero
  obtain ⟨i,here⟩ := List.getElem?_of_mem mem
  obtain ⟨s,n,h,rfl,at_⟩ := joined.all i g here
  obtain ⟨x,at',same,rank,_⟩ := joined.placed s n h at_
  obtain rfl := Option.some.inj (here.symm.trans at')
  obtain ⟨c,os,holds,kind⟩ := kinds s n h at_
  have weak := (bald_resolve_walk.walk_own holds kind).2.2.mpr (rank.symm.trans zero)
  rw [weak] at same
  generalize g.def = d at same some_
  cases same
  cases some_

/-- **Every global of the walk keeps its number and its section.** -/
theorem sections_stay {may must bounds xs shards gs shards' gs'} (tabled : Tabled look spell shards gs)
    (s : Settled look spell may must bounds xs shards gs shards' gs') (ranked : ∀ g ∈ gs, (placedAt g.def).isSome → g.rank ≠ 0#u8)
    (free : Unbound spell bounds xs gs) {i : Nat} {g : Assign.Global (σ := σ)} (here : gs[i]? = some g) :
    ∃ g', gs'[i]? = some g' ∧ spell g'.name = spell g.name ∧ placedAt g'.def = placedAt g.def := by
  have mem := List.mem_of_getElem? here
  have found := (tabled _ i).mpr ⟨g,here,rfl⟩
  have still := s.numbers _ _ found
  obtain ⟨g',there,named⟩ := (s.tabled _ i).mp still
  have at_ : bald_resolve_assign.At look shards gs (spell g.name) = some g := by unfold bald_resolve_assign.At; rw [found]; exact here
  have at' {x} (h : bald_resolve_assign.At look shards' gs' (spell g.name) = some x) : x = g' := by
    unfold bald_resolve_assign.At at h
    rw [still] at h
    exact Option.some.inj (h.symm.trans there)
  refine ⟨g',there,named,?_⟩
  -- A definition without a section, in both tables.
  have none_ (x : Assign.Definition) (is : g'.def = x) (no : placedAt x = none) (late : ¬(latest xs (spell g.name) = none ∧
      (bounds = true → ¬Three (spell g.name)))) : placedAt g'.def = placedAt g.def := by
    rw [is,no]
    cases h : placedAt g.def with
    | none => rfl
    | some _ => exact absurd (free g mem (by rw [h]; rfl)) late
  by_cases three : bounds = true ∧ Three (spell g.name)
  · obtain ⟨x,h,own,_⟩ := s.own three.1 _ three.2
    obtain rfl := at' h
    exact none_ _ own rfl fun h => h.2 three.1 three.2
  have three : bounds = true → ¬Three (spell g.name) := fun a b => three ⟨a,b⟩
  cases v : latest xs (spell g.name) with
  | some w =>
    obtain ⟨x,h,value,_⟩ := s.defsym _ w three v
    obtain rfl := at' h
    exact none_ _ value rfl fun h => by simp_all
  | none =>
    by_cases zero : g.rank = 0#u8
    · have plain : placedAt g.def = none := by
        cases h : placedAt g.def with
        | none => rfl
        | some _ => exact absurd zero (ranked g mem (by rw [h]; rfl))
      rw [plain]
      have open_ : ∀ x, bald_resolve_assign.At look shards gs (spell g.name) = some x → x.rank = 0#u8 := fun x h => by
        cases at_.symm.trans h; exact zero
      obtain ⟨_,⟨x,h,is⟩ | is | ⟨is,_⟩ | is⟩ := s.rest _ g' three v open_ (by unfold bald_resolve_assign.At; rw [still]; exact there)
      · cases at_.symm.trans h; rw [is]; exact plain
      all_goals rw [is]; rfl
    · obtain ⟨x,h,is,_⟩ := s.object _ g three v at_ zero
      obtain rfl := at' h
      rw [is]

#print axioms Joined.ranked
#print axioms sections_stay
end BindFinish
