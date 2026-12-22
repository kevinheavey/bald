import LinkReferencePacking

/-! Consecutive sections of one permission class can share a load.
Initialized data must precede the zero tail. A new load can skip a
large virtual gap without reserving any corresponding file bytes. -/
namespace LinkReference.Packing
open LinkObjects

def Before (g h : Group) := g.perm = h.perm ∧ (g.zero → h.zero) ∧ g.delta = h.delta

theorem Before.trans {a b c : Group} (x : Before a b) (y : Before b c) : Before a c :=
  ⟨x.1.trans y.1,fun z => y.2.1 (x.2.1 z),x.2.2.trans y.2.2⟩

structure Run where
  first : Group
  rest : List Group
  order : (first :: rest).Pairwise Before

def Run.groups (r : Run) := r.first :: r.rest

/-- A script can deliberately leave an unmapped page between outputs.
Keep read-only NOBITS off file-backed pages. Consecutive anonymous
reservations can still use one load, including over-aligned sections. -/
def nearby (g h : Group) :=
  (g.zero || !h.zero || h.perm != 4) &&
  match g.requested, h.requested with
  | some a, some b => decide (b < up (finish a g.parts g.padding) + page)
  | none, none =>
    if h.zero then decide (h.align ≤ page) || (g.separateZero && h.separateZero)
    else decide (h.align ≤ fileAlignment)
  | _, _ => decide (h.align ≤ page)

instance (g h : Group) : Decidable (Before g h) := by unfold Before; infer_instance

def prepend (g : Group) : List Run → List Run
  | [] => [⟨g,[],by simp⟩]
  | r::rs =>
    if h : Before g r.first ∧ nearby g r.first then
      ⟨g,r.groups,by
        refine List.pairwise_cons.mpr ⟨?_,r.order⟩
        intro t m
        rcases List.mem_cons.mp m with rfl | tail
        · exact h.1
        exact h.1.trans ((List.pairwise_cons.mp r.order).1 _ tail)⟩ :: rs
    else ⟨g,[],by simp⟩ :: r :: rs

def runs (gs : List Group) := gs.foldr prepend []

theorem grouped (gs : List Group) : (runs gs).flatMap Run.groups = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (prepend g (runs gs)).flatMap _ = _
    cases h : runs gs with
    | nil => rw [h] at ih; exact congrArg (g :: ·) ih
    | cons r rs =>
      rw [h] at ih
      rw [prepend]
      split <;> exact congrArg (g :: ·) ih

structure Placed where
  group : Group
  addr : Nat

def Placed.pieces (s : Placed) := place s.addr s.group.parts s.group.padding
def Placed.stop (s : Placed) := finish s.addr s.group.parts s.group.padding

def locate (n : Nat) (g : Group) : Placed :=
  ⟨g,roundTo g.align (max n (g.requested.getD 0))⟩

theorem locate_spec (n : Nat) (g : Group) :
    n ≤ (locate n g).addr ∧ (locate n g).addr % g.align = 0 := by
  obtain ⟨lo,hit,_⟩ := rounded g.positive (max n (g.requested.getD 0))
  exact ⟨Nat.le_trans (Nat.le_max_left ..) lo,hit⟩

def arrange : Nat → List Group → List Placed
  | _, [] => []
  | n, g::gs =>
    let s := locate n g
    s :: arrange s.stop gs

theorem arranged (n : Nat) (gs : List Group) : (arrange n gs).map Placed.group = gs := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih => simp [arrange,locate,ih]

theorem begins {n : Nat} {gs : List Group} {s : Placed} (m : s ∈ arrange n gs) :
    n ≤ s.addr ∧ s.addr % s.group.align = 0 := by
  induction gs generalizing n with
  | nil => contradiction
  | cons g gs ih =>
    rw [arrange,List.mem_cons] at m
    rcases m with rfl | tail
    · exact locate_spec n g
    obtain ⟨lo,h⟩ := ih tail
    exact ⟨Nat.le_trans (locate_spec n g).1 (Nat.le_trans (advances ..) lo),h⟩

theorem ordered (n : Nat) (gs : List Group) :
    (arrange n gs).Pairwise (fun s t => s.stop ≤ t.addr) := by
  induction gs generalizing n with
  | nil => exact .nil
  | cons g gs ih =>
    rw [arrange,List.pairwise_cons]
    exact ⟨fun _ mem => (begins mem).1,ih _⟩

/-- Fold from the front. At the first NOBITS section the initialized
extent is final, even if that section has a large alignment. -/
def limit (disk : Bool) : Nat → List Placed → Nat
  | n, [] => n
  | n, s::ss => if disk && s.group.zero then n else limit disk s.stop ss

def Follows (n : Nat) (ss : List Placed) :=
  (∀ s ∈ ss, n ≤ s.addr) ∧ ss.Pairwise (fun s t => s.stop ≤ t.addr) ∧
    (ss.map Placed.group).Pairwise Before

theorem limits {n : Nat} {ss : List Placed} (h : Follows n ss) :
    n ≤ limit true n ss ∧ limit true n ss ≤ limit false n ss ∧
    ∀ s ∈ ss, s.stop ≤ limit false n ss ∧
      (if s.group.zero then limit true n ss ≤ s.addr else s.stop ≤ limit true n ss) := by
  induction ss generalizing n with
  | nil => simp [limit]
  | cons s ss ih =>
    simp only [Follows,List.forall_mem_cons,List.pairwise_cons,List.map_cons,
      List.forall_mem_map] at h
    obtain ⟨⟨lo,all⟩,⟨next,pairs⟩,order,perm⟩ := h
    obtain ⟨first,last,inside⟩ := ih (n := s.stop) ⟨next,pairs,perm⟩
    have before : n ≤ s.stop := Nat.le_trans lo (advances ..)
    simp only [limit,Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_false,List.forall_mem_cons]
    cases z : s.group.zero with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      exact ⟨Nat.le_trans before first,last,⟨Nat.le_trans first last,first⟩,inside⟩
    | true =>
      simp only [ite_true]
      refine ⟨Nat.le_refl _,Nat.le_trans before (Nat.le_trans first last),
        ⟨Nat.le_trans first last,lo⟩,?_⟩
      intro t m
      rw [ite_eq_left ((order t m).2.1 z)]
      exact ⟨(inside t m).1,all t m⟩

structure Region where
  run : Run
  cursor : Nat
  disk : Nat

namespace Region

def addr (r : Region) := (locate r.cursor r.run.first).addr
def sections (r : Region) := arrange r.cursor r.run.groups
def stop (r : Region) := limit false r.addr r.sections
def backed (r : Region) := limit true r.addr r.sections
/-- Earliest file offset at or after the disk cursor with the same
page offset as the virtual address. The cursor itself may be inside a
page when two file mappings have identical translations. -/
def file (r : Region) := r.disk + (r.addr + page - r.disk % page) % page
def fileStop (r : Region) := r.file + (r.backed - r.addr)
def perm (r : Region) := r.run.first.perm
def physical (r : Region) := r.run.first.loadAt r.addr

theorem first (r : Region) : locate r.cursor r.run.first ∈ r.sections := List.mem_cons_self

theorem follows (r : Region) : Follows r.addr r.sections := by
  refine ⟨?_,ordered ..,by rw [sections,arranged]; exact r.run.order⟩
  intro s mem
  rw [sections,Run.groups,arrange,List.mem_cons] at mem
  rcases mem with rfl | tail
  · exact Nat.le_refl _
  exact Nat.le_trans (advances ..) (begins tail).1

theorem permissions {r : Region} {s : Placed} (m : s ∈ r.sections) :
    r.perm = s.group.perm := by
  have inside := List.mem_map_of_mem (f := Placed.group) m
  rw [sections,arranged,Run.groups,List.mem_cons] at inside
  rcases inside with eq | tail
  · rw [eq]; rfl
  exact ((List.pairwise_cons.mp r.run.order).1 _ tail).1

theorem translation {r : Region} {s : Placed} (m : s ∈ r.sections)
    (fits : ∀ t ∈ r.sections, ∀ a ∈ t.group.requested, t.addr = a) :
    r.physical + s.addr = s.group.loadAt s.addr + r.addr := by
  have firstPlaced := fits _ r.first
  have placed := fits s m
  have eq : r.run.first.delta = s.group.delta := by
    have member := List.mem_map_of_mem (f := Placed.group) m
    rw [sections,arranged,Run.groups,List.mem_cons] at member
    rcases member with same | tail
    · rw [same]
    exact ((List.pairwise_cons.mp r.run.order).1 _ tail).2.2
  change ∀ a ∈ r.run.first.requested, r.addr = a at firstPlaced
  rw [← Group.translated firstPlaced,← Group.translated placed] at eq
  unfold physical
  omega

theorem extents (r : Region) : r.cursor ≤ r.addr ∧ r.addr ≤ r.backed ∧ r.backed ≤ r.stop :=
  ⟨(locate_spec ..).1,(limits r.follows).1,(limits r.follows).2.1⟩

theorem spans {r : Region} {s : Placed} (m : s ∈ r.sections) :
    r.addr ≤ s.addr ∧ s.stop ≤ r.stop ∧
      (if s.group.zero then r.backed ≤ s.addr else s.stop ≤ r.backed) :=
  ⟨r.follows.1 _ m,(limits r.follows).2.2 _ m⟩

end Region
end LinkReference.Packing
