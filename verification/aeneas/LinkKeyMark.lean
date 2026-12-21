import LinkKeyGather

/-! Model one completion for each successful keyed lookup. A zero read
can cause a redundant store even if a second worker marked that cell
in the meantime. A nonzero read requires an earlier mark. The proof
starts at the zero-filled allocation and ends after all workers join. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 1800000

inductive Marks : List Nat → List Std.U8 → List Std.U8 → Prop
  | done (xs) : Marks [] xs xs
  | store {xs ys i js} (inside : i < xs.length)
      (rest : Marks js (xs.set i 1#u8) ys) : Marks (i::js) xs ys
  | skip {xs ys i js} (prior : xs[i]? = some 1#u8)
      (rest : Marks js xs ys) : Marks (i::js) xs ys

variable {is : List Nat} {xs ys : List Std.U8}

theorem Marks.effect (h : Marks is xs ys) :
    ys.length = xs.length ∧ ∀ j : Nat, ys[j]? = if j ∈ is then some 1#u8 else xs[j]? := by
  induction h with
  | done => simp
  | @store xs ys i js inside _ ih =>
    refine ⟨by rw [ih.1,List.length_set],?_⟩
    intro j
    rw [ih.2]
    by_cases eq : i = j
    · subst j
      simp [inside]
    · simp [List.getElem?_set_ne eq,Ne.symm eq]
  | @skip xs ys i js prior _ ih =>
    refine ⟨ih.1,?_⟩
    intro j
    rw [ih.2]
    by_cases eq : i = j
    · subst j
      simp [prior]
    · simp [Ne.symm eq]

theorem Marks.complete (inside : ∀ i ∈ is, i < xs.length) : ∃ ys, Marks is xs ys := by
  induction is generalizing xs with
  | nil => exact ⟨_,.done _⟩
  | cons i js ih =>
    obtain ⟨ys,run⟩ := ih (xs := xs.set i 1#u8)
      (fun j mem => by rw [List.length_set]; exact inside j (by simp [mem]))
    exact ⟨ys,.store (inside i (by simp)) run⟩

def touched (qs : List Label) := qs.filterMap Label.cell

def barrier (n : Std.Usize) (qs : List Label) : List Std.U8 :=
  (List.range n.val).map fun j => if j ∈ touched qs then 1#u8 else 0#u8

variable {n : Std.Usize} {qs : List Label}

theorem marked (order : is.Perm (touched qs))
    (run : Marks is (List.replicate n.val 0#u8) ys) :
    ys = barrier n qs := by
  refine List.ext_getElem? fun j => ?_
  simp only [run.effect.2,order.mem_iff,List.getElem?_replicate,barrier,List.getElem?_map]
  by_cases inside : j < n.val
  · rw [List.getElem?_range inside]
    by_cases h : j ∈ touched qs <;> simp [h,inside]
  have away : j ∉ is := by
    intro mem
    have atJ := run.effect.2 j
    rw [List.getElem?_eq_none (by rw [run.effect.1,List.length_replicate]; omega),
      ite_eq_left mem] at atJ
    contradiction
  rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]
  simp [inside,mt order.mem_iff.mpr away]

theorem frozen {rows : List Row} (read : gather n rows = ok qs)
    (order : is.Perm (touched qs)) :
    Marks is (List.replicate n.val 0#u8) ys ↔ ys = barrier n qs := by
  refine ⟨marked order,fun eq => ?_⟩
  have bounded : ∀ j ∈ is, j < (List.replicate n.val 0#u8).length := by
    intro j member
    rw [List.length_replicate]
    obtain ⟨⟨s,q⟩,inList,get⟩ := List.mem_filterMap.mp (order.mem_iff.mp member)
    have valid := legal read _ inList
    cases q with
    | extra => contradiction
    | key k =>
      have id : k.val-1 = j := Option.some.inj get
      change 0 < k.val ∧ k.val ≤ n.val ∧ k.val < 2^31 at valid
      omega
  obtain ⟨zs,done⟩ := Marks.complete bounded
  rw [eq,← marked order done]
  exact done

end LinkReference.Keys
