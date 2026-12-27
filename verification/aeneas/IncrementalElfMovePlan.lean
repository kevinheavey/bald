import FreedWrites
import IncrementalElfWritesStamp

/-! Stream 11. For bounded file-backed contributions the old ranges are
filled first. Fresh pieces can reclaim any of those bytes. This covers
the plain section case of elf-replace apply, without relocation fields. -/
namespace IncrementalElf.Moving
open ReplacedLink (Layout Placed Did Moves Free Follows)
open AnyOrder (W put)
variable {N : Type}

/-- Virtual address, allocated file offset and bytes of a call to put. -/
abbrev Request := Nat × W UInt8

def erase (trap : UInt8) (p : Placed N UInt8) : Request :=
  (p.address,p.start,List.replicate (p.stop - p.start) (if p.source.runs then trap else 0))

def place (p : Placed N UInt8) : Request := (p.address,FreedWrites.raw p)

def requests (trap : UInt8) (gone fresh : List (Placed N UInt8)) :=
  gone.map (erase trap) ++ fresh.map place

/-- The allocator gives the exact live file extents. For abandoned data,
the ownership check must permit clearing. Only the space left unclaimed
needs to match the layout's padding. -/
structure Plan (new : Layout N UInt8) (gone fresh : List (Placed N UInt8))
    (trap : UInt8) (clears : Nat → Nat → Bool) (length : Nat) : Prop where
  abandoned : ∀ p ∈ gone, p.start < p.stop ∧ p.stop ≤ length
  gate : ∀ p ∈ gone, (p.source.runs || clears p.address (p.stop - p.start)) = true
  padding : ∀ p ∈ gone, ∀ j, p.Has j → (∀ q ∈ new.placed, ¬ q.Has j) →
    new.rest j = some (if p.source.runs then trap else 0)
  live : ∀ p ∈ fresh, p.start < p.stop ∧ p.stop ≤ length ∧ p.stop = p.start + p.source.bytes.length
  plain : ∀ p ∈ fresh, ∀ k, k < p.source.bytes.length → p.source.field new.names p.address k = none

variable {old new : Layout N UInt8} {kept gone fresh : List (Placed N UInt8)}
  {trap : UInt8} {clears : Nat → Nat → Bool} {length : Nat}

theorem Plan.bounds (plan : Plan new gone fresh trap clears length) :
    ∀ r ∈ requests trap gone fresh, r.2.2 ≠ [] ∧ r.2.1 + r.2.2.length ≤ length := by
  intro r h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨lo,hi⟩ := plan.abandoned p m
    simp only [erase,ne_eq,List.replicate_eq_nil_iff,List.length_replicate]; omega
  · obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨lo,hi,sz⟩ := plan.live p m
    simp only [place,FreedWrites.raw,ne_eq,← List.length_eq_zero_iff]; omega

private def freed (clears : Nat → Nat → Bool) (p : Placed N UInt8) : FreedWrites.Range :=
  ⟨p.start,p.stop - p.start,p.source.runs,clears p.address (p.stop - p.start)⟩

private theorem covers (c : Nat → Nat → Bool) (p : Placed N UInt8) (j : Nat) :
    (freed c p).Has j ↔ p.Has j := by
  simp only [FreedWrites.Range.Has,freed,Placed.Has]; omega

/-- Coverage follows from the extents, even when the new owner partially
overlaps the abandoned range. No equation to a new file is required. -/
theorem did (file : List UInt8) (moves : Moves old new kept gone fresh)
    (free : Free new kept fresh) (plan : Plan new gone fresh trap clears file.length) :
    Did new gone fresh (file[·]?) ((((requests trap gone fresh).map Prod.snd).foldl put file)[·]?) := by
  have list : (requests trap gone fresh).map Prod.snd =
      (gone.map (freed clears)).filterMap (FreedWrites.write trap 0) ++ fresh.map FreedWrites.raw := by
    have one : ∀ p ∈ gone, FreedWrites.write trap 0 (freed clears p) = some (erase trap p).2 := by
      intro p m
      have nz : p.stop - p.start ≠ 0 := by have := (plan.abandoned p m).1; omega
      simp [FreedWrites.write,freed,plan.gate p m,nz,erase]; rfl
    rw [requests,List.map_append,List.map_map,List.map_map,List.filterMap_map]
    congr 1
    clear moves free plan
    induction gone with
    | nil => rfl
    | cons p ps ih =>
      rw [List.map_cons,List.filterMap_cons,Function.comp_apply,Function.comp_apply,one p List.mem_cons_self]
      exact congrArg (List.cons _) (ih fun q m => one q (List.mem_cons_of_mem _ m))
  have fits : ∀ w ∈ (requests trap gone fresh).map Prod.snd, w.1 + w.2.length ≤ file.length := by
    intro w hw
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp hw
    exact (plan.bounds r m).2
  rw [list] at fits ⊢
  refine FreedWrites.raw_did ?_ fits (fun p h => moves.after.mem_iff.mpr (List.mem_append_right _ h))
    free.apart (fun p h => (plan.live p h).2.2) plan.plain ?_
  · constructor
    · intro r m _ j hit
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      exact ⟨p,h,(covers _ _ _).mp hit⟩
    · intro r m _ j hit gap
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      exact plan.padding p h j ((covers _ _ _).mp hit) gap
  · intro p h j hit _
    exact ⟨_,List.mem_map_of_mem h,plan.gate p h,(covers _ _ _).mpr hit⟩

#print axioms Plan.bounds
#print axioms did
end IncrementalElf.Moving
