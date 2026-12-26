import FreedWrites

/-! Interface to the loop in bald-elf-replace/src/apply.rs. The input is
a list of (address, size, executable) as in plan.freed. The state can
include both the pending writes and the mutable rooms. The loop is
modelled here, not extracted. The per-call premise is the effect on
PutBytes.now in PutBytes.put_exact at the selected Home offset. -/
open AnyOrder (W put)
open ReplacedLink (Layout Placed Did)
open FreedWrites (Range write raw)
namespace FreedLoop

abbrev Record := Nat × Nat × Bool

variable {β σ ν : Type} (clears : Nat → Nat → Bool) (offset : Nat → Nat)

/-- Address resolution is needed only for nonempty writes. -/
def mapped (r : Record) : Range :=
  ⟨offset r.1,r.2.1,r.2.2,clears r.1 r.2.1⟩

variable (trap zero : β) (send : σ → Nat → List β → Option σ)

/-- usize::try_from(size).unwrap_or(0) on a host with maximum index limit.
An error from put aborts the loop. -/
def run (limit : Nat) : List Record → σ → Option σ
  | [], state => some state
  | (start,size,exec) :: rest, state => do
    let next ← if exec || clears start size then
      send state start (List.replicate (if size ≤ limit then size else 0) (if exec then trap else zero))
    else some state
    run limit rest next

variable (now : σ → List β) {records : List Record} {limit : Nat} {s t : σ}

/-- A successful call on an empty slice changes nothing. A nonempty
call updates exactly the addressed bytes of the file. -/
def Stores : Prop := ∀ state a bytes next, send state a bytes = some next →
  now next = if bytes.isEmpty then now state else put (now state) (offset a,bytes)

theorem run_exact (stores : Stores offset send now)
    (sizes : ∀ r ∈ records, r.2.1 ≤ limit)
    (ok : run clears trap zero send limit records s = some t) :
    now t = ((records.map (mapped clears offset)).filterMap (write trap zero)).foldl put (now s) := by
  induction records generalizing s with
  | nil => simp [run] at ok; subst t; rfl
  | cons r rest ih =>
    obtain ⟨a,size,exec⟩ := r
    have fits : size ≤ limit := sizes (a,size,exec) (by simp)
    have tail := fun x m => sizes x (List.mem_cons_of_mem _ m)
    by_cases go : (exec || clears a size) = true
    · simp only [run,go,ite_true,fits] at ok
      cases h : send s a (List.replicate size (if exec then trap else zero)) with
      | none => simp [h] at ok
      | some u =>
        rw [ih (s := u) tail (by simpa [h] using ok),stores _ _ _ _ h]
        by_cases empty : size = 0 <;> simp [mapped,write,go,empty]
    · apply ih tail (s := s) (by simpa [run,go] using ok) |>.trans
      simp [mapped,write,go]

/-- Derive coverage and ownership from the file extents of the actual
old pieces. No alignment, order or separation between old ranges is
needed. Only ranges with file bytes need pass the data gate. -/
def extent (p : Placed ν β) : Record := (p.address,p.stop - p.start,p.source.runs)

theorem applied {new : Layout ν β} {gone fresh : List (Placed ν β)}
    (stores : Stores offset send now)
    (sizes : ∀ p ∈ gone, p.stop - p.start ≤ limit)
    (home : ∀ p ∈ gone, p.start < p.stop → offset p.address = p.start)
    (gate : ∀ p ∈ gone, p.start < p.stop → (p.source.runs || clears p.address (p.stop - p.start)) = true)
    (padding : ∀ p ∈ gone, ∀ j, p.Has j → (∀ q ∈ new.placed, ¬q.Has j) →
      new.rest j = some (if p.source.runs then trap else zero))
    (ok : run clears trap zero send limit (gone.map extent) s = some t)
    (fits : ∀ w ∈ ((gone.map extent).map (mapped clears offset)).filterMap (write trap zero) ++ fresh.map raw,
      w.1 + w.2.length ≤ (now s).length)
    (placed : ∀ p ∈ fresh, p ∈ new.placed)
    (apart : fresh.Pairwise ReplacedLink.Clear)
    (size : ∀ p ∈ fresh, p.stop = p.start + p.source.bytes.length)
    (plain : ∀ p ∈ fresh, ∀ k, k < p.source.bytes.length → p.source.field new.names p.address k = none) :
    Did new gone fresh ((now s)[·]?) (((fresh.map raw).foldl put (now t))[·]?) := by
  have sizes' : ∀ r ∈ gone.map extent, r.2.1 ≤ limit := by simpa [extent] using sizes
  rw [run_exact clears offset trap zero send now stores sizes' ok,← List.foldl_append]
  have hit (p) (m : p ∈ gone) (j) :
      (mapped clears offset (extent p)).Has j ↔ p.Has j := by
    simp only [Range.Has,mapped,extent,Placed.Has]
    by_cases nonempty : p.start < p.stop
    · rw [home p m nonempty]; omega
    · omega
  apply FreedWrites.raw_did _ fits placed apart size plain
  · intro p m j h _
    have mem := List.mem_map_of_mem (f := mapped clears offset) (List.mem_map_of_mem (f := extent) m)
    exact ⟨_,mem,gate p m (Nat.lt_of_le_of_lt h.1 h.2),(hit p m j).mpr h⟩
  · constructor
    · intro r mem _ j h
      obtain ⟨_,member,rfl⟩ := List.mem_map.mp mem
      obtain ⟨p,m,rfl⟩ := List.mem_map.mp member
      exact ⟨p,m,(hit p m j).mp h⟩
    · intro r mem _ j h gap
      obtain ⟨_,member,rfl⟩ := List.mem_map.mp mem
      obtain ⟨p,m,rfl⟩ := List.mem_map.mp member
      exact padding p m j ((hit p m j).mp h) gap

#print axioms run_exact
#print axioms applied
end FreedLoop
