import LinkReferenceDynamicRuntimeOffsetProofs

/-! Unsized STT_FUNCs retain their ABI size and use a separate, bounded
extent for reading instructions. No function or data declaration later
in the same section may begin inside the compared interval. -/
namespace LinkReference.Dynamic
open Relr.Elf

theorem beforeBoundary (s : Objects.Symbol) (n k : Nat) (ts : List Objects.Symbol) :
    k ≤ boundary s n ts ↔ k ≤ n ∧ ∀ t ∈ ts, t.sect = s.sect →
      (t.kind = 1 ∨ t.kind = 2) → s.value < t.value → k ≤ t.value := by
  induction ts generalizing n with
  | nil => simp [boundary]
  | cons t ts ih =>
    simp only [boundary,List.foldl_cons] at *
    split
    · rename_i test
      simp only [Bool.and_eq_true, Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at test
      have both : k ≤ min n t.value ↔ k ≤ n ∧ k ≤ t.value := by omega
      rw [ih,both]
      simp only [List.forall_mem_cons]
      exact ⟨fun h => ⟨h.1.1,fun _ _ _ => h.1.2,h.2⟩,
        fun h => ⟨⟨h.1,h.2.1 test.1.1 test.1.2 test.2⟩,h.2.2⟩⟩
    · rename_i test
      rw [ih]
      simp only [List.forall_mem_cons]
      exact ⟨fun h => ⟨h.1,fun sec kind later => False.elim (test (by
        simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
        exact ⟨⟨sec,kind⟩,later⟩)),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem nonemptyBoundary {s : Objects.Symbol} {n : Nat} (inside : s.value < n)
    (ts : List Objects.Symbol) : s.value < boundary s n ts :=
  (beforeBoundary s n (s.value+1) ts).mpr ⟨inside,fun _ _ _ _ later => later⟩

namespace RuntimeCompare
open Relr.Dynamic.Runtime (Call)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {ref : Bool} {p : Position}

theorem unsizedExtent (h : Caller s false p) (inferred : p.label.inferred = true) :
    ∃ a ∈ s.syms, a.name = p.label.name ∧ a.kind = 2 ∧ a.size = 0 ∧ a.value = p.address ∧
      ∀ t ∈ s.syms, t.sect = a.sect → (t.kind = 1 ∨ t.kind = 2) →
        p.address < t.value → p.address+p.label.size ≤ t.value := by
  have found := h.1.2.2.2.2.2
  simp only [Bool.false_eq_true,ite_false,matching,inferred,ite_true] at found
  have member : p.address ∈ candidates s.obj s.syms p.label := by rw [found]; exact List.mem_singleton_self _
  simp only [candidates,inferred,ite_true,List.mem_eraseDups,List.mem_map,List.mem_filter,
    Bool.and_eq_true,beq_iff_eq] at member
  obtain ⟨a,⟨⟨mem,⟨name,_⟩,_⟩,⟨kind,zero⟩,bound⟩,eq⟩ := member
  refine ⟨a,mem,name,kind,zero,eq,?_⟩
  rw [← eq]
  exact ((beforeBoundary a _ _ s.syms).mp (Nat.le_of_eq bound.symm)).2

theorem unsizedEntry (h : Caller s ref p) (dso : x.job.startup.isNone = true)
    (inferred : p.label.inferred = true) {e : Export} (member : e ∈ x.job.exports)
    (kind : e.kind = 2) (name : e.name = p.label.name) (start : e.value = p.label.offset) :
    ∃ i, Exported s.obj e p.address i ∧ s.obj.size i = 0 ∧
      ∀ (t : Schedule s) (calls : List Call), Body x p (t.mem calls) := by
  obtain ⟨size,i,_,exported⟩ := h.1.2.2.2.2.1 dso e member kind name start
  simp only [inferred,ite_true] at size
  exact ⟨i,exported,exported.2.2.2.1.trans size,fun t calls => body t calls h⟩

end RuntimeCompare
end LinkReference.Dynamic
