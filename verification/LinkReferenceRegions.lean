import LinkReferenceRuns

/-! Lay runs out in disjoint pages. Section and contribution file
coordinates are translations in the containing load. For NOBITS, use
the end of its file image, as the stripped-image audit does. -/
namespace LinkReference
open LinkObjects Packing
namespace Packing

def allocate : Nat → Nat → List Run → List Region
  | _, _, [] => []
  | n, f, a::as =>
    let r : Region := ⟨a,n,f⟩
    r :: allocate (up r.stop) (up r.fileStop) as

theorem inventory (n f : Nat) (as : List Run) :
    (allocate n f as).map Region.run = as := by
  induction as generalizing n f with
  | nil => rfl
  | cons a as ih => simp [allocate,ih]

def extent (disk : Bool) : Nat → Nat → List Run → Nat
  | n, f, [] => if disk then f else n
  | n, f, a::as =>
    let r : Region := ⟨a,n,f⟩
    extent disk (up r.stop) (up r.fileStop) as

theorem advances_disk (r : Region) : r.disk ≤ r.fileStop :=
  Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)

theorem monotone (n f : Nat) (as : List Run) :
    n ≤ extent false n f as ∧ f ≤ extent true n f as := by
  induction as generalizing n f with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons a as ih =>
    let r : Region := ⟨a,n,f⟩
    obtain ⟨x,y,z⟩ := r.extents
    obtain ⟨hi,cap⟩ := ih (up r.stop) (up r.fileStop)
    exact ⟨Nat.le_trans x (Nat.le_trans y (Nat.le_trans z (Nat.le_trans (up_spec _).1 hi))),
      Nat.le_trans (advances_disk r) (Nat.le_trans (up_spec _).1 cap)⟩

theorem bounds {n f : Nat} {as : List Run} {r : Region} (m : r ∈ allocate n f as) :
    n ≤ r.addr ∧ f ≤ r.file ∧ r.stop ≤ extent false n f as ∧ r.fileStop ≤ extent true n f as := by
  induction as generalizing n f with
  | nil => contradiction
  | cons a as ih =>
    rw [allocate,List.mem_cons] at m
    let t : Region := ⟨a,n,f⟩
    rcases m with rfl | tail
    · obtain ⟨hi,cap⟩ := monotone (up t.stop) (up t.fileStop) as
      exact ⟨t.extents.1,Nat.le_add_right ..,Nat.le_trans (up_spec _).1 hi,
        Nat.le_trans (up_spec _).1 cap⟩
    obtain ⟨lo,start,hi,cap⟩ := ih tail
    obtain ⟨x,y,z⟩ := t.extents
    exact ⟨Nat.le_trans x (Nat.le_trans y (Nat.le_trans z (Nat.le_trans (up_spec _).1 lo))),
      Nat.le_trans (advances_disk t) (Nat.le_trans (up_spec _).1 start),hi,cap⟩

theorem congruent {n f : Nat} {as : List Run} {r : Region} (m : r ∈ allocate n f as)
    (aligned : f % page = 0) : r.file % page = r.addr % page := by
  induction as generalizing n f with
  | nil => contradiction
  | cons a as ih =>
    rw [allocate,List.mem_cons] at m
    rcases m with rfl | tail
    · simp [Region.file,Nat.add_mod,aligned]
    exact ih tail (up_spec _).2.2

theorem separate (n f : Nat) (as : List Run) :
    (allocate n f as).Pairwise (fun r t => up r.stop ≤ t.addr ∧ r.fileStop ≤ t.file) := by
  induction as generalizing n f with
  | nil => exact .nil
  | cons a as ih =>
    rw [allocate,List.pairwise_cons]
    exact ⟨fun _ m => ⟨(bounds m).1,Nat.le_trans (up_spec _).1 (bounds m).2.1⟩,ih _ _⟩

/-- The unbacked tail has a single file offset, independent of the
number of NOBITS sections. Compute it once for the whole load. -/
structure OutputSection where
  region : Region
  placed : Placed
  diskEnd : Nat
  diskEnd_eq : diskEnd = region.fileStop

def Region.outputs (r : Region) :=
  let endPos := r.fileStop
  r.sections.map fun s => (⟨r,s,endPos,rfl⟩ : OutputSection)

def OutputSection.offset (s : OutputSection) (zero : Bool) (addr : Nat) :=
  if zero then s.diskEnd else s.region.file + (addr - s.region.addr)

def OutputSection.file (s : OutputSection) :=
  s.offset s.placed.group.zero s.placed.addr

theorem Region.outputs_ordered (rs : List Region)
    (h : rs.Pairwise (fun r t => up r.stop ≤ t.addr ∧ r.fileStop ≤ t.file)) :
    (rs.flatMap Region.outputs).Pairwise (fun x y => x.placed.stop ≤ y.placed.addr) := by
  rw [List.pairwise_flatMap]
  constructor
  · intro r _
    rw [outputs,List.pairwise_map]
    exact r.follows.2.1
  apply List.Pairwise.imp _ h
  intro r t pair x mx y my
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mx
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp my
  exact Nat.le_trans (spans ms).2.1 (Nat.le_trans (up_spec _).1 (Nat.le_trans pair.1 (spans mu).1))

end Packing

end LinkReference
