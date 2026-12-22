import LinkPatchProgram
import LinkReferenceSeparation
import LinkDelta

/-! Race freedom for the window-only path. Nonempty output
contributions must be disjoint, including their protected holes.
The source slices and operation list stay immutable. -/
namespace LinkPatch.Parallel
open Relr Relr.Store LinkReference

def tasks (ops : List Copy) := ops.filter (fun c => !c.input.isEmpty)

def prepare (n : Nat) (ops : List Copy) :=
  ops.all (fun c => c.ready n && c.input.all (· < 256)) &&
  Intervals.check ((tasks ops).map fun c => ⟨c.base,c.input.length⟩)

def Separated (x y : Copy) :=
  x.base + x.input.length ≤ y.base ∨ y.base + y.input.length ≤ x.base

theorem checked {n ops} (ok : prepare n ops) :
    (∀ c ∈ ops, c.base + c.input.length ≤ n ∧ valid c.input.length 0 c.windows ∧
      ∀ x ∈ c.input, x < 256) ∧ (tasks ops).Pairwise Separated := by
  simpa only [prepare,Copy.ready,Bool.and_eq_true,List.all_eq_true,Intervals.separated,
    List.pairwise_map,decide_eq_true_eq,and_assoc] using! ok

private theorem empty (base : Nat) {pos : Nat} {ws : List Window}
    (ok : valid 0 pos ws) : copies base [] pos ws = [] := by
  induction ws generalizing pos with
  | nil => simp [copies,gap]
  | cons w ws ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [copies,ih ok.2,gap,ite_eq_right (by omega)]
    rfl

/-- Rust omits zero-length destinations before splitting the buffer.
Removing them cannot remove any stores. -/
theorem active (ops : List Copy) {n} (ok : ∀ c ∈ ops, c.ready n) :
    (tasks ops).flatMap Copy.writes = ops.flatMap Copy.writes := by
  induction ops with
  | nil => rfl
  | cons c cs ih =>
    rw [List.forall_mem_cons] at ok
    rw [tasks,List.filter_cons,List.flatMap_cons]
    split
    · rw [List.flatMap_cons,← tasks,ih ok.2]
    · rename_i h
      have zero : c.input = [] := by simpa using h
      have v := (Bool.and_eq_true ..).mp ok.1
      have noWrites : c.writes = [] := by
        rw [zero,List.length_nil] at v
        rw [Copy.writes,zero,empty _ v.2]
      rw [noWrites,List.nil_append]
      exact ih ok.2

private theorem one_gap (base a b : Nat) (input : List Nat) :
    (gap base input a b).Pairwise LinkDelta.Apart ∧
    ∀ w ∈ gap base input a b, stop w ≤ base+b ∧ ∀ x ∈ w.bytes, x ∈ input := by
  unfold gap
  split
  · refine ⟨List.pairwise_singleton ..,?_⟩
    intro w mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨by simp only [stop,List.length_take,List.length_drop]; omega,
      fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)⟩
  · simp

private theorem within (base : Nat) (input : List Nat) {pos : Nat} {ws : List Window}
    (ok : valid input.length pos ws) :
    (copies base input pos ws).Pairwise LinkDelta.Apart ∧
    ∀ w ∈ copies base input pos ws, ∀ x ∈ w.bytes, x ∈ input := by
  induction ws generalizing pos with
  | nil =>
    have g := one_gap base pos input.length input
    exact ⟨g.1,fun w h => (g.2 w h).2⟩
  | cons w ws ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨first,fit⟩ := one_gap base pos w.start input
    obtain ⟨rest,source⟩ := ih ok.2
    rw [copies,List.pairwise_append]
    refine ⟨⟨first,rest,?_⟩,?_⟩
    · intro a head b tail
      have pre := (fit a head).1
      have post := (ranges base input ok.2 tail).1
      exact .inl (by omega)
    · intro a h
      rcases List.mem_append.mp h with h | h
      · exact (fit a h).2
      · exact source a h

theorem isolation {n ops} (ok : prepare n ops) :
    (ops.flatMap Copy.writes).Pairwise LinkDelta.Apart ∧
    LinkDelta.Fits n (ops.flatMap Copy.writes) := by
  obtain ⟨all,apart⟩ := checked ok
  constructor
  · have ready : ∀ c ∈ ops, c.ready n := fun c h =>
      (Bool.and_eq_true ..).mpr ⟨decide_eq_true (all c h).1,(all c h).2.1⟩
    rw [← active ops ready,List.pairwise_flatMap]
    have pass (c : Copy) (h : c ∈ tasks ops) := (all c (List.mem_filter.mp h).1).2.1
    refine ⟨fun c h => (within _ _ (pass c h)).1,?_⟩
    apply List.Pairwise.imp_of_mem _ apart
    intro a b ha hb disjoint x hx y hy
    obtain ⟨lo,hi⟩ := ranges a.base a.input (pass a ha) hx
    obtain ⟨left,right⟩ := ranges b.base b.input (pass b hb) hy
    unfold Separated at disjoint
    unfold LinkDelta.Apart
    omega
  · intro w h
    obtain ⟨c,mem,inside⟩ := List.mem_flatMap.mp h
    obtain ⟨space,valid,byte⟩ := all c mem
    exact ⟨Nat.le_trans (ranges c.base c.input valid inside).2 space,
      fun x m => byte x ((within c.base c.input valid).2 w inside x m)⟩

end LinkPatch.Parallel
