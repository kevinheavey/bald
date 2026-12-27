import DriverNoGrowthSelection
import DriverNoGrowth
import DriverPositiveExampleCommand

/-! Derive the kept positions of the fixed-address GNU PC32 pair before scan.
The input list counts zero-size allocated sections as well. -/
namespace LinkReference.Equivalence.DriverNoGrowPair
open SystemLink SystemLink.Meaning SystemLink.Stages DriverNoGrowth
open DriverPositiveExample.PC (a inputs program settles trims fate index)
open SystemExample (b)
open DriverRouteEvidence.Witness (o1)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Enumerate by file ordinal and section header slot, independently of atoms. -/
def allocated (os : Array ObjectFile) : List Section :=
  let r : Resolved := { files := os }
  (Live.places r).filter fun s => (Live.at' r s.1 s.2).alloc

theorem mem_allocated (r : Resolved) (f n : Nat) :
    (f,n) ∈ allocated r.files ↔ Live.Place r f n ∧ (Live.at' r f n).alloc = true := by
  change (f,n) ∈ (Live.places r).filter (fun s => (Live.at' r s.1 s.2).alloc) ↔ _
  rw [List.mem_filter,Live.mem_places]

/-- Consumed notes and traces need separate treatment even without GC. -/
theorem exact_sections {p : Selection} (h : Selected p) (plain : Frameless p.link.source)
    (ordinary : ∀ f n, Live.Place p.link.source f n →
      Live.consumed (Live.at' p.link.source f n) = false)
    (none : ∀ f n, Live.Place p.link.source f n →
      p.link.source.dropped[f]!.contains n = false) (f n : Nat) :
    (f,n) ∈ p.sections ↔ (f,n) ∈ allocated p.link.source.files := by
  rw [mem_allocated]
  have candidate : (f,n) ∈ p.sections ↔ Live.candidate p.link.source f n = true := by
    constructor
    · intro mem
      obtain ⟨x,hx,pos⟩ := mem_sections.mp mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pos
      exact (h.source x hx).1
    · intro cand
      exact h.ordinary f n ⟨Live.candidate_place cand,cand,plain _ _ cand⟩
  rw [candidate]
  constructor
  · intro cand
    exact ⟨Live.candidate_place cand,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cand).1).1⟩
  · rintro ⟨place,alloc⟩
    change ((Live.at' p.link.source f n).alloc && !Live.consumed (Live.at' p.link.source f n) &&
      !p.link.source.dropped[f]!.contains n) = true
    rw [alloc,ordinary f n place,none f n place]
    rfl

theorem choice : Chosen.choose o1 inputs (System.named inputs fate.link) = .ok program := by
  unfold Chosen.choose
  rw [settles]
  change (trim inputs fate index).bind _ = _
  rw [trims]
  rfl

theorem objects : program.link.source.files = #[a,b] := by kernel_rfl

/-- Replay the two competitions in input order, passing the first set of
signatures into the second. Neither object contributes a group. -/
def losses (x y : ObjectFile) : Array (Std.HashSet Nat) :=
  let first := Choosing.compete {} x.comdats
  #[first.2,(Choosing.compete first.1 y.comdats).2]

theorem no_groups : a.comdats = [] ∧ b.comdats = [] := by constructor <;> kernel_rfl

theorem no_loss : program.link.source.dropped = #[{},{}] := by
  have run : program.link.source.dropped = losses a b := by kernel_rfl
  rw [run,losses,no_groups.1,no_groups.2]
  rfl

private theorem headers : ∀ f n, Live.Place program.link.source f n →
    (Live.at' program.link.source f n).index = n ∧
    Frames.named (Live.at' program.link.source f n) = false ∧
    Live.consumed (Live.at' program.link.source f n) = false := by
  have check : ((Live.places program.link.source).all fun (f,n) =>
      let d := Live.at' program.link.source f n
      d.index == n && (!Frames.named d && !Live.consumed d)) = true := by
    unfold Live.places Live.at'
    rw [objects]
    kernel_rfl
  simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at check
  exact fun f n place => check (f,n) ((Live.mem_places _).mpr place)

theorem selection : Selected program :=
  selected choice (by kernel_rfl) fun f n cand => (headers f n (Live.candidate_place cand)).1

theorem plain : Frameless program.link.source :=
  fun f n cand => (headers f n (Live.candidate_place cand)).2.1

theorem undropped (i j : Nat) (place : Live.Place program.link.source i j) :
    program.link.source.dropped[i]!.contains j = false := by
  have bound := place.1
  rw [objects] at bound
  change i < 2 at bound
  rw [no_loss]
  have cases' : i = 0 ∨ i = 1 := by omega
  rcases cases' with rfl | rfl <;> simp

theorem survives (f n : Nat) : (f,n) ∈ program.sections ↔ (f,n) ∈ allocated #[a,b] := by
  rw [← objects]
  exact exact_sections selection plain (fun i j place => (headers i j place).2.2) undropped f n

theorem unchanged (c : Chosen) :
    c.extra program = [] ∧ program.grown (c.extra program) = program ∧
    ∀ f n, (f,n) ∈ (program.grown (c.extra program)).sections ↔ (f,n) ∈ allocated #[a,b] := by
  refine ⟨selection.extra c,selection.unchanged c plain,?_⟩
  rw [selection.unchanged c plain]
  exact survives

theorem positions : allocated #[a,b] = [(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)] := by kernel_rfl

#print axioms unchanged
end LinkReference.Equivalence.DriverNoGrowPair
