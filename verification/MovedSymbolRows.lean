import ReplacedLink

/-! The two collections used by `bald_elf_replace_symtab::rewrite`. Addresses and
sizes below are the natural values of the u64 fields. In particular the end of
a range does not wrap. The two collections forget ownership independently. -/
namespace MovedSymbolRows
open ReplacedLink (Layout Placed Follows)

structure Range where
  start : Nat
  size : Nat
  executable : Bool

/-- Projection of the old half of an (object, Old) pair. Only the presence
of the section map matters here. Each global carries its pinned address. -/
structure Old (ν : Type) where
  present : Bool
  ranges : List Range
  globals : List (ν × Nat)

variable {ν β : Type}

/-- The input to Spans::new in replaced::<CODE>. -/
def replaced (code : Bool) (objects : List (Old ν)) : List (Nat × Nat) :=
  ((objects.flatMap fun o => if o.present then [] else o.ranges).filter
    fun r => r.executable || !code).map fun r => (r.start, r.size)

def globals (objects : List (Old ν)) : List ν :=
  objects.flatMap fun o => o.globals.map Prod.fst

def Covers (ranges : List (Nat × Nat)) (a : Nat) : Prop :=
  ∃ r ∈ ranges, r.1 ≤ a ∧ a < r.1 + r.2

theorem covers_iff {objects : List (Old ν)} {a : Nat} :
    Covers (replaced false objects) a ↔
      ∃ o ∈ objects, o.present = false ∧ ∃ r ∈ o.ranges, r.start ≤ a ∧ a < r.start + r.size := by
  constructor
  · rintro ⟨_,mem,inside⟩
    obtain ⟨r,filtered,rfl⟩ := List.mem_map.mp mem
    obtain ⟨o,mem,rs⟩ := List.mem_flatMap.mp (List.mem_filter.mp filtered).1
    cases h : o.present with
    | true => simp [h] at rs
    | false => exact ⟨o,mem,h,r,by simpa [h] using rs,inside⟩
  · rintro ⟨o,mem,h,r,rs,inside⟩
    refine ⟨_,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨?_,by simp⟩,rfl⟩,inside⟩
    exact List.mem_flatMap.mpr ⟨o,mem,by simpa [h] using rs⟩

theorem globals_iff {objects : List (Old ν)} {n : ν} :
    n ∈ globals objects ↔ ∃ o ∈ objects, ∃ a, (n,a) ∈ o.globals := by
  simp [globals,List.mem_flatMap,List.mem_map]

/-- One sufficient source of a change. A pin of the defining object lies
in one of that object's rewritten ranges, possibly non-executable. -/
def Definition (objects : List (Old ν)) (n : ν) (a : Nat) : Prop :=
  ∃ o ∈ objects, (n,a) ∈ o.globals ∧ o.present = false ∧
    ∃ r ∈ o.ranges, r.start ≤ a ∧ a < r.start + r.size

theorem collected {objects : List (Old ν)} {n : ν} {a : Nat} (d : Definition objects n a) :
    Covers (replaced false objects) a ∧ n ∈ globals objects := by
  obtain ⟨o,mem,pin,rest⟩ := d
  exact ⟨covers_iff.mpr ⟨o,mem,rest⟩,globals_iff.mpr ⟨o,mem,a,pin⟩⟩

/-- Every name read by a retained symbol row escapes at least one of the
two tests. This suffices even if several definitions change together. -/
theorem follows {old new : Layout ν β} {kept : List (Placed ν β)} {objects : List (Old ν)}
    (changed : ∀ n, new.names n ≠ old.names n → Definition objects n (old.names n))
    (retained : ∀ p ∈ kept, ∀ n ∈ p.source.reads,
      Covers (replaced false objects) (old.names n) → n ∉ globals objects) :
    Follows old new kept := by
  intro p mem n reads
  apply Classical.byContradiction
  intro moved
  obtain ⟨hit,key⟩ := collected (changed n moved)
  exact retained p mem n reads hit key

/-- Set one symbol's address, leaving the rest of the layout unconstrained. -/
theorem single [DecidableEq ν] {old new : Layout ν β} {objects : List (Old ν)}
    {name : ν} {destination : Nat} (d : Definition objects name (old.names name))
    (set : ∀ n, new.names n = if n = name then destination else old.names n) :
    ∀ n, new.names n ≠ old.names n → Definition objects n (old.names n) := by
  intro n changed
  by_cases h : n = name
  · subst n
    exact d
  · exact (changed (by simpa [h] using set n)).elim

#print axioms follows
#print axioms single
end MovedSymbolRows
