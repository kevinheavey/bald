import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Multiset.AddSub

/-! A parallel traversal ends at the reachability closure, however its steps
interleave. Workers take sections from the batches, walk their edges and mark
each target; the worker that wins a mark puts the target into a batch. -/
namespace Drain
variable {Node : Type} (edges : Node → List Node)

/-- What the threads share, and where each of them is. -/
structure State where
  marked : Set Node
  /-- Sections in batches, wherever those are. -/
  waiting : Multiset Node
  /-- Sections being expanded, with the targets still to mark. -/
  open_ : Multiset (List Node)

/-- One step of some thread. The read-modify-write of a mark is one step. -/
inductive Step : State (Node := Node) → State (Node := Node) → Prop
  | expand (m s w o) : Step ⟨m,s ::ₘ w,o⟩ ⟨m,w,edges s ::ₘ o⟩
  | win (m w t rest o) (new : t ∉ m) : Step ⟨m,w,(t :: rest) ::ₘ o⟩ ⟨insert t m,t ::ₘ w,rest ::ₘ o⟩
  | lose (m w t rest o) (old : t ∈ m) : Step ⟨m,w,(t :: rest) ::ₘ o⟩ ⟨m,w,rest ::ₘ o⟩
  | finish (m w o) : Step ⟨m,w,[] ::ₘ o⟩ ⟨m,w,o⟩

/-- `b` is reached from `a` along edges. -/
def Reach : Node → Node → Prop := Relation.ReflTransGen fun a b => b ∈ edges a

private structure Sound (start : Set Node) (s : State (Node := Node)) : Prop where
  grows : start ⊆ s.marked
  reached : ∀ n ∈ s.marked, ∃ a ∈ start, Reach edges a n
  waits : ∀ n ∈ s.waiting, n ∈ s.marked
  targets : ∀ ts ∈ s.open_, ∀ t ∈ ts, ∃ a ∈ start, Reach edges a t
  pending : ∀ n ∈ s.marked, n ∈ s.waiting ∨ ∀ t ∈ edges n, t ∈ s.marked ∨ ∃ ts ∈ s.open_, t ∈ ts

private theorem sound_step {start : Set Node} {a b : State (Node := Node)} (h : Sound edges start a)
    (step : Step edges a b) : Sound edges start b := by
  obtain ⟨grows,reached,waits,targets,pending⟩ := h
  cases step with
  | expand m s w o =>
    refine ⟨grows,reached,fun n hn => waits n (Multiset.mem_cons_of_mem hn),?_,?_⟩
    · intro ts hts t ht
      rcases Multiset.mem_cons.mp hts with rfl | old
      · obtain ⟨a,ha,path⟩ := reached s (waits s (Multiset.mem_cons_self s w))
        exact ⟨a,ha,path.tail ht⟩
      · exact targets ts old t ht
    · intro n hn
      by_cases same : n = s
      · subst same
        exact .inr fun t ht => .inr ⟨_,Multiset.mem_cons_self _ _,ht⟩
      rcases pending n hn with wait | done
      · exact .inl ((Multiset.mem_cons.mp wait).resolve_left same)
      · exact .inr fun t ht => (done t ht).imp_right fun ⟨ts,hts,i⟩ => ⟨ts,Multiset.mem_cons_of_mem hts,i⟩
  | win m w t rest o new =>
    have source := targets _ (Multiset.mem_cons_self _ o) t List.mem_cons_self
    refine ⟨fun n hn => .inr (grows hn),?_,?_,?_,?_⟩
    · rintro n (rfl | old)
      · exact source
      · exact reached n old
    · intro n hn
      rcases Multiset.mem_cons.mp hn with rfl | old
      · exact .inl rfl
      · exact .inr (waits n old)
    · intro ts hts u hu
      rcases Multiset.mem_cons.mp hts with rfl | old
      · exact targets _ (Multiset.mem_cons_self _ o) u (List.mem_cons_of_mem _ hu)
      · exact targets ts (Multiset.mem_cons_of_mem old) u hu
    · rintro n (rfl | old)
      · exact .inl (Multiset.mem_cons_self _ _)
      rcases pending n old with wait | done
      · exact .inl (Multiset.mem_cons_of_mem wait)
      · refine .inr fun u hu => ?_
        rcases done u hu with marked | ⟨ts,hts,i⟩
        · exact .inl (.inr marked)
        rcases Multiset.mem_cons.mp hts with rfl | other
        · rcases List.mem_cons.mp i with rfl | i
          · exact .inl (.inl rfl)
          · exact .inr ⟨rest,Multiset.mem_cons_self _ _,i⟩
        · exact .inr ⟨ts,Multiset.mem_cons_of_mem other,i⟩
  | lose m w t rest o old =>
    refine ⟨grows,reached,waits,?_,?_⟩
    · intro ts hts u hu
      rcases Multiset.mem_cons.mp hts with rfl | other
      · exact targets _ (Multiset.mem_cons_self _ o) u (List.mem_cons_of_mem _ hu)
      · exact targets ts (Multiset.mem_cons_of_mem other) u hu
    · intro n hn
      refine (pending n hn).imp_right fun done u hu => ?_
      rcases done u hu with marked | ⟨ts,hts,i⟩
      · exact .inl marked
      rcases Multiset.mem_cons.mp hts with rfl | other
      · rcases List.mem_cons.mp i with rfl | i
        · exact .inl old
        · exact .inr ⟨rest,Multiset.mem_cons_self _ _,i⟩
      · exact .inr ⟨ts,Multiset.mem_cons_of_mem other,i⟩
  | finish m w o =>
    refine ⟨grows,reached,waits,fun ts hts => targets ts (Multiset.mem_cons_of_mem hts),?_⟩
    intro n hn
    refine (pending n hn).imp_right fun done u hu => (done u hu).imp_right ?_
    rintro ⟨ts,hts,i⟩
    rcases Multiset.mem_cons.mp hts with rfl | other
    · cases i
    · exact ⟨ts,other,i⟩

/-- When no work is left, exactly what the marked sections reach is marked, for
any order of the threads' steps. The worklist holds every marked section with an unmarked target. -/
theorem closure (start : Set Node) (worklist : Multiset Node) (listed : ∀ n ∈ worklist, n ∈ start)
    (rest : ∀ n ∈ start, n ∈ worklist ∨ ∀ t ∈ edges n, t ∈ start) (final : Set Node)
    (run : Relation.ReflTransGen (Step edges) ⟨start,worklist,0⟩ ⟨final,0,0⟩) :
    final = {n | ∃ a ∈ start, Reach edges a n} := by
  have sound : Sound edges start ⟨final,0,0⟩ := by
    generalize e : (⟨final,0,0⟩ : State (Node := Node)) = last at run
    clear e
    induction run with
    | refl =>
      exact ⟨fun _ h => h,fun n hn => ⟨n,hn,.refl⟩,listed,fun ts h => absurd h (Multiset.notMem_zero ts),
        fun n hn => (rest n hn).imp_right fun h t ht => .inl (h t ht)⟩
    | tail _ step ih => exact sound_step edges ih step
  ext n
  constructor
  · exact sound.reached n
  · rintro ⟨a,ha,path⟩
    induction path with
    | refl => exact sound.grows ha
    | tail _ edge ih =>
      rcases sound.pending _ ih with wait | done
      · exact absurd wait (Multiset.notMem_zero _)
      · rcases done _ edge with marked | ⟨ts,h,_⟩
        · exact marked
        · exact absurd h (Multiset.notMem_zero _)

#print axioms closure
end Drain
