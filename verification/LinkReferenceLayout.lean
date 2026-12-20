import LinkObjects
import LinkHistory

/-!
One page-aligned load per contribution. No adjacency,
symbol value, previous layout or gap supplied by a producer is needed.
The file cursor skips NOBITS while the virtual cursor reserves its pages.
-/
namespace LinkReference
open LinkObjects LinkPlan

def page := 4096
def origin := 0x400000
def up (n : Nat) := (n + 4095) / 4096 * 4096

theorem up_spec (n : Nat) : n ≤ up n ∧ up n < n + page ∧ up n % page = 0 := by
  unfold up page
  omega

def fileSize (p : Part) := if p.zeroFill then 0 else p.size

theorem fileSize_le (p : Part) : fileSize p ≤ p.size := by
  unfold fileSize
  split <;> simp

structure Slot where
  part : Part
  pos : Nat
  file : Nat

def Slot.base (s : Slot) : Base := ⟨s.part.block.id, origin + s.pos, s.file⟩
def Slot.stop (s : Slot) := s.pos + s.part.size
def Slot.next (s : Slot) := up s.stop
def Slot.fileStop (s : Slot) := s.file + fileSize s.part
def Slot.fileNext (s : Slot) := up s.fileStop

def assign : Nat → Nat → List Part → List Slot
  | _, _, [] => []
  | pos, file, p :: ps =>
    ⟨p,pos,file⟩ :: assign (up (pos+p.size)) (up (file+fileSize p)) ps

def extent (size : Part → Nat) : Nat → List Part → Nat
  | pos, [] => pos
  | pos, p :: ps => extent size (up (pos+size p)) ps

theorem preserved (pos file : Nat) (ps : List Part) : (assign pos file ps).map Slot.part = ps := by
  induction ps generalizing pos file with
  | nil => rfl
  | cons p ps ih => simp [assign,ih]

private theorem advances (pos n : Nat) : pos ≤ up (pos+n) :=
  Nat.le_trans (Nat.le_add_right ..) (up_spec _).1

theorem monotone (size : Part → Nat) (pos : Nat) (ps : List Part) : pos ≤ extent size pos ps := by
  induction ps generalizing pos with
  | nil => exact Nat.le_refl _
  | cons p ps ih => exact Nat.le_trans (advances ..) (ih _)

theorem within {pos file : Nat} {ps : List Part} {s : Slot} (mem : s ∈ assign pos file ps) :
    (pos ≤ s.pos ∧ s.next ≤ extent Part.size pos ps) ∧
    (file ≤ s.file ∧ s.fileNext ≤ extent fileSize file ps) := by
  induction ps generalizing pos file with
  | nil => contradiction
  | cons p ps ih =>
    rw [assign,List.mem_cons] at mem
    simp only [extent]
    rcases mem with rfl | tail
    · exact ⟨⟨Nat.le_refl _,monotone ..⟩,Nat.le_refl _,monotone ..⟩
    obtain ⟨⟨a,b⟩,c,d⟩ := ih tail
    exact ⟨⟨Nat.le_trans (advances ..) a,b⟩,Nat.le_trans (advances ..) c,d⟩

theorem aligned {pos file : Nat} (a : pos % page = 0) (b : file % page = 0) (ps : List Part) :
    ∀ s ∈ assign pos file ps, s.pos % page = 0 ∧ s.file % page = 0 := by
  induction ps generalizing pos file with
  | nil => simp [assign]
  | cons p ps ih =>
    rw [assign,List.forall_mem_cons]
    exact ⟨⟨a,b⟩,ih (up_spec _).2.2 (up_spec _).2.2⟩

theorem separated (pos file : Nat) (ps : List Part) :
    (assign pos file ps).Pairwise (fun s t => s.next ≤ t.pos ∧ s.fileNext ≤ t.file) := by
  induction ps generalizing pos file with
  | nil => exact .nil
  | cons p ps ih =>
    rw [assign,List.pairwise_cons]
    exact ⟨fun _ m => ⟨(within m).1.1,(within m).2.1⟩,ih _ _⟩

/-- Include a read-only image of the ELF and program headers and a
non-executable stack declaration. Section zero can denote an absolute. -/
def beginAt (j : Job) := up (64 + 56*(j.parts.length+2))
def slots (j : Job) := assign (beginAt j) (beginAt j) j.parts
def endAt (j : Job) := extent Part.size (beginAt j) j.parts
def fileEnd (j : Job) := extent fileSize (beginAt j) j.parts
def layout (j : Job) : Layout :=
  (slots j).map Slot.base ++ if j.setting.isSome then [⟨0,0,0⟩] else []

theorem layout_exact (j : Job) :
    (slots j).map Slot.part = j.parts ∧
    (slots j).Pairwise (fun s t => s.next ≤ t.pos ∧ s.fileNext ≤ t.file) ∧
    ∀ s ∈ slots j, 64 + 56*(j.parts.length+2) ≤ s.pos ∧
      s.pos % page = 0 ∧ s.stop ≤ endAt j := by
  refine ⟨preserved ..,separated ..,fun s mem => ?_⟩
  obtain ⟨lo,hi⟩ := (within mem).1
  exact ⟨Nat.le_trans (up_spec _).1 lo,(aligned (up_spec _).2.2 (up_spec _).2.2 _ s mem).1,
    Nat.le_trans (up_spec _).1 hi⟩

theorem file_exact {j : Job} {s : Slot} (mem : s ∈ slots j) :
    beginAt j ≤ s.file ∧ s.file % page = 0 ∧ s.fileStop ≤ fileEnd j :=
  ⟨(within mem).2.1,(aligned (up_spec _).2.2 (up_spec _).2.2 _ s mem).2,
    Nat.le_trans (up_spec _).1 (within mem).2.2⟩

private theorem lookup_base {l : Layout} (distinct : (l.map Base.id).Nodup)
    {b : Base} (mem : b ∈ l) : atId l b.id = b := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [atId,List.find?_cons]
    have neq : x.id ≠ b.id := fun h => distinct.1 (h.symm ▸ List.mem_map_of_mem Base.id tail)
    simpa [atId,List.find?_cons,neq] using ih distinct.2 tail

theorem address {j : Job} (placed : covered j.source (layout j)) {s : Slot} (m : s ∈ slots j) :
    atId (layout j) s.part.block.id = s.base := by
  have distinct := of_decide_eq_true ((Bool.and_eq_true _ _).mp placed).1
  exact lookup_base distinct (List.mem_append_left _ (List.mem_map_of_mem Slot.base m))

def Apart (l : Layout) (p q : Part) : Prop :=
  let a := (atId l p.block.id).address
  let b := (atId l q.block.id).address
  a + p.size ≤ b ∨ b + q.size ≤ a

instance (l : Layout) (p q : Part) : Decidable (Apart l p q) := by
  unfold Apart
  infer_instance

/-- Distinct zero-initialized objects must keep distinct identities, even
when they contain no file-backed sites. Absolute symbols use base zero. -/
def Positioned (j : Job) (l : Layout) :=
  (j.setting.isSome → atId l 0 = ⟨0,0,0⟩) ∧
  (∀ p ∈ j.parts, atId l p.block.id ∈ l) ∧ j.parts.Pairwise (Apart l)

instance (j : Job) (l : Layout) : Decidable (Positioned j l) := by
  unfold Positioned
  infer_instance

theorem positioned {j : Job} (placed : covered j.source (layout j)) :
    Positioned j (layout j) := by
  refine ⟨?_,?_,?_⟩
  · intro abs
    have distinct := of_decide_eq_true ((Bool.and_eq_true _ _).mp placed).1
    apply lookup_base (b := ⟨0,0,0⟩) distinct
    exact List.mem_append_right _ (by simp [abs])
  · intro p part
    rw [← (layout_exact j).1] at part
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp part
    rw [address placed m]
    exact List.mem_append_left _ (List.mem_map_of_mem _ m)
  · rw [← (layout_exact j).1,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (layout_exact j).2.1
    intro s t es et h
    simp only [Apart,address placed es,address placed et,Slot.base]
    have cap : s.pos + s.part.size ≤ t.pos := Nat.le_trans (up_spec _).1 h.1
    exact .inl (by omega)

end LinkReference
