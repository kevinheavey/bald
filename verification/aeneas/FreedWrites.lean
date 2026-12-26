import RightWrites

/-! The loop over plan.freed in bald-elf-replace/src/apply.rs, after mapping
addresses to file offsets (PutBytes.put_exact). A later write, for example
a jump at an old function address, takes precedence over the fill. -/
open AnyOrder (W Covers put)
open ReplacedLink (Layout Placed Did)
open RightWrites (Right)
namespace FreedWrites

variable {ν β : Type}

/-- A record of plan.freed with the offset returned for start. For a
skipped record the offset is immaterial. Size must fit usize. -/
structure Range where
  offset : Nat
  size : Nat
  executable : Bool
  clears : Bool

def Range.Has (r : Range) (j : Nat) : Prop :=
  r.offset ≤ j ∧ j < r.offset + r.size

/-- The call to put with vec![fill; size]. put ignores an empty slice. -/
def write (trap zero : β) (r : Range) : Option (W β) :=
  if (r.executable || r.clears) && r.size != 0 then
    some (r.offset, List.replicate r.size (if r.executable then trap else zero))
  else none

variable {trap zero : β} {rs : List Range} {new : Layout ν β}
  {gone fresh : List (Placed ν β)} {file : List β} {later : List (W β)}

/-- Facts needed of the plan and the full link at the chosen layout.
The rest rule is needed only outside the pieces of the new layout. -/
structure Plan (new : Layout ν β) (gone : List (Placed ν β))
    (rs : List Range) (trap zero : β) : Prop where
  owned : ∀ r ∈ rs, (r.executable || r.clears) → ∀ j, r.Has j → ∃ p ∈ gone, p.Has j
  padding : ∀ r ∈ rs, (r.executable || r.clears) → ∀ j, r.Has j →
    (∀ p ∈ new.placed, ¬p.Has j) → new.rest j = some (if r.executable then trap else zero)

theorem right (plan : Plan new gone rs trap zero)
    {w : W β} (mem : w ∈ rs.filterMap (write trap zero))
    {j : Nat} (hit : Covers j w) (free : ∀ p ∈ fresh, ¬p.Has j) :
    Right new gone fresh (file[·]?) j w.2[j - w.1]? := by
  obtain ⟨r,m,h⟩ := List.mem_filterMap.mp mem
  unfold write at h
  split at h
  · rename_i guard
    have ok := (Bool.and_eq_true_iff.mp guard).1
    cases h
    simp only [Covers,List.length_replicate] at hit
    refine ⟨fun p a b => (free p a b).elim,fun _ gap => ?_,fun absent _ _ => ?_⟩
    · rw [plan.padding r m ok j hit gap]
      simp [show j - r.offset < r.size by omega]
    · obtain ⟨p,a,b⟩ := plan.owned r m ok j hit
      exact (absent p a b).elim
  · contradiction

/-- Nonempty bytes in an eligible range cannot disappear in the loop. -/
theorem covered {r : Range} (m : r ∈ rs) (ok : (r.executable || r.clears) = true)
    {j : Nat} (hit : r.Has j) :
    ∃ w ∈ rs.filterMap (write trap zero), Covers j w := by
  unfold Range.Has at hit
  refine ⟨(r.offset,List.replicate r.size (if r.executable then trap else zero)),
    List.mem_filterMap.mpr ⟨r,m,?_⟩,?_⟩
  · simp [write,ok,show r.size ≠ 0 by omega]
  · simpa [Covers] using hit

/-- The prefix of fills leaves only the suffix's last writes to prove.
A later store can cover part or all of an old range. -/
theorem filled_did (plan : Plan new gone rs trap zero)
    (fits : ∀ w ∈ rs.filterMap (write trap zero) ++ later, w.1 + w.2.length ≤ file.length)
    (moved : ∀ p ∈ fresh, ∀ j, p.Has j → ∃ w ∈ later, Covers j w)
    (vacated : ∀ p ∈ gone, ∀ j, p.Has j → (∀ q ∈ new.placed, ¬q.Has j) →
      (∀ w ∈ later, ¬Covers j w) → ∃ r ∈ rs, (r.executable || r.clears) = true ∧ r.Has j)
    (written : ∀ before w after, later = before ++ w :: after → ∀ j, Covers j w →
      (∀ v ∈ after, ¬Covers j v) → Right new gone fresh (file[·]?) j w.2[j - w.1]?) :
    Did new gone fresh (file[·]?) (((rs.filterMap (write trap zero) ++ later).foldl put file)[·]?) := by
  apply RightWrites.did fits
  · intro before w after eq j hit last
    rcases List.append_eq_append_iff.mp eq with ⟨gap,a,b⟩ | ⟨gap,a,b⟩
    · subst later
      exact written gap w after rfl j hit last
    · cases gap with
      | nil =>
        simp only [List.nil_append] at b
        exact written [] w after b.symm j hit last
      | cons x xs =>
        simp only [List.cons_append,List.cons.injEq] at b
        obtain ⟨rfl,rfl⟩ := b
        apply right plan (by rw [a]; simp) hit
        intro p m has
        obtain ⟨v,n,c⟩ := moved p m j has
        exact last v (by simp [n]) c
  · intro j miss
    have noLater : ∀ w ∈ later, ¬Covers j w := fun w m => miss w (by simp [m])
    refine ⟨?_,?_,fun _ _ _ => rfl⟩
    · intro p m has
      obtain ⟨w,n,h⟩ := moved p m j has
      exact (noLater w n h).elim
    · rintro ⟨p,m,has⟩ gap
      obtain ⟨r,n,ok,h⟩ := vacated p m j has gap noLater
      obtain ⟨w,k,c⟩ := covered (trap := trap) (zero := zero) n ok h
      exact (miss w (by simp [k]) c).elim

#print axioms right
#print axioms covered
#print axioms filled_did

/-- A concrete suffix for sections copied without relocation or slack.
Empty sections occupy no byte, even between two adjacent sections. -/
def raw (p : Placed ν β) : W β := (p.start,p.source.bytes)

theorem raw_did (plan : Plan new gone rs trap zero)
    (fits : ∀ w ∈ rs.filterMap (write trap zero) ++ fresh.map raw, w.1 + w.2.length ≤ file.length)
    (placed : ∀ p ∈ fresh, p ∈ new.placed)
    (apart : fresh.Pairwise ReplacedLink.Clear)
    (size : ∀ p ∈ fresh, p.stop = p.start + p.source.bytes.length)
    (plain : ∀ p ∈ fresh, ∀ k, k < p.source.bytes.length → p.source.field new.names p.address k = none)
    (vacated : ∀ p ∈ gone, ∀ j, p.Has j → (∀ q ∈ new.placed, ¬q.Has j) →
      ∃ r ∈ rs, (r.executable || r.clears) = true ∧ r.Has j) :
    Did new gone fresh (file[·]?) (((rs.filterMap (write trap zero) ++ fresh.map raw).foldl put file)[·]?) := by
  apply filled_did plan fits _ (fun p m j h gap _ => vacated p m j h gap)
  · intro before w after eq j hit _
    have mem : w ∈ fresh.map raw := by rw [eq]; simp
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp mem
    change p.start ≤ j ∧ j < p.start + p.source.bytes.length at hit
    have has : p.Has j := by simpa [Placed.Has,size p m] using hit
    refine ⟨?_,fun _ gap => (gap p (placed p m) has).elim,fun _ no _ => (no p m has).elim⟩
    intro q n h
    have distinct : fresh.Pairwise (fun a b => a = b ∨ ReplacedLink.Clear a b) :=
      apart.imp fun c => .inr c
    have both := distinct.forall_of_forall_of_flip (fun _ _ => .inl rfl)
      (apart.imp fun c => .inr c.symm) m n
    have same := both.resolve_right fun c => c.has has h
    subst q
    simp [raw,PatchedLink.Written.byte,Placed.piece,hit.2,plain p m _ (show j - p.start < p.source.bytes.length by omega)]
  · intro p m j h
    exact ⟨raw p,List.mem_map_of_mem m,by simpa [Covers,raw,Placed.Has,size p m] using h⟩

#print axioms raw_did

end FreedWrites
