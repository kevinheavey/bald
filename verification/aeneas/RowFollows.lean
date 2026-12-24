import ArrangeRows
import NamedBounds

/-! `NamedBounds.Follows` from the packed row of an output section, for the names that stand for its ends. -/
open LinkObjects LinkPlan LinkReference BaldStage
namespace RowFollows
open NamedBounds (Follows)

/-- The row has these inputs in order. Between them it can have empty ones that move nothing, such as those
that the reference leaves out. -/
inductive Thin : List Part → List Cargo → Prop
  | nil : Thin [] []
  | part {p ps xs} (rest : Thin ps xs) : Thin (p :: ps) (cargo p :: xs)
  | skip {x ps xs} (empty : x.2.room = 0) (loose : x.2.align = 1) (rest : Thin ps xs) : Thin ps (x :: xs)

theorem up_round (a n : Nat) : RunPacking.up a n = Packing.roundTo a n := by
  unfold RunPacking.up Packing.roundTo
  rw [Nat.mul_comm]
  by_cases h : a = 0
  · simp [h]
  · rw [show n + (a-1) = n + a - 1 by omega]

theorem up_one (n : Nat) : RunPacking.up 1 n = n := by unfold RunPacking.up; omega

theorem follows_from {g : Plan} {qs : List Part} {xs : List Cargo} (thin : Thin qs xs) : ∀ n,
    (∀ q ∈ qs, ∀ m, (cargo q,m) ∈ xs.zip (RunPacking.pack n (xs.map Prod.snd)).1 → (g.place q.block.id).2 = m) →
    Follows g n qs (RunPacking.pack n (xs.map Prod.snd)).2 := by
  induction thin with
  | nil => intro n _; exact rfl
  | @part p ps xs _ ih =>
    intro n placed
    have here : (g.place p.block.id).2 = RunPacking.up (max 1 p.alignment) n := placed p List.mem_cons_self _ (by
      simp only [List.map_cons,RunPacking.pack,List.zip_cons_cons]; exact List.mem_cons_self)
    refine ⟨here.trans (up_round ..),?_⟩
    rw [here]
    exact ih _ fun q mq m mm => placed q (List.mem_cons_of_mem _ mq) m (by
      simp only [List.map_cons,RunPacking.pack,List.zip_cons_cons]; exact List.mem_cons_of_mem _ mm)
  | @skip x ps xs empty loose _ ih =>
    intro n placed
    have same : RunPacking.up x.2.align n + x.2.room = n := by rw [loose,empty,up_one]; rfl
    simp only [List.map_cons,RunPacking.pack] at placed ⊢
    rw [same] at placed ⊢
    exact ih n fun q mq m mm => placed q mq m (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ mm)

/-- **The inputs of a section follow each other** from its start to its end, if the row fills the section. -/
theorem follows_row {d sizes} {σ : Type} [bald_output_apply_types.Foreign σ] {s : Sections} {m : BaldStage.Match} {b : BaldStage.Binding σ} {t : Target}
    {out : Nat → Nat} {items : Nat → List Cargo} (R : Rows d sizes s m b t out items) {g : Plan} {k : Nat} {qs : List Part}
    (thin : Thin qs (items k)) (home : ∀ q ∈ qs, out q.block.id = k)
    (place : ∀ q ∈ qs, g.place q.block.id = seatOf out items q.block.id) {size : Nat}
    (full : size = (RunPacking.pack 0 ((items k).map Prod.snd)).2) : Follows g 0 qs size ∧ ∀ q ∈ qs, (g.place q.block.id).1 = k := by
  subst full
  refine ⟨follows_from thin 0 fun q mq n mn => ?_,fun q mq => by rw [place q mq]; exact home q mq⟩
  have := R.seat (p := q) (n := n) (by rw [home q mq]; exact mn)
  rw [place q mq,this]

#print axioms follows_row
end RowFollows
