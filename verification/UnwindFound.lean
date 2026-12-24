import UnwindStage
import UnwindRead

/-! When a search table finds each record: if its rows are in the order of the code, and no two functions overlap. This holds for every kind
of output. Rows for the PLT can come in between. -/
namespace SystemLink.Stages
open Meaning

/-- A row with the bytes of code that it stands for. -/
structure Span where
  code : Nat
  size : Nat
  record : Nat

def Span.row (s : Span) : Unwind.Row := (s.code,s.record)

/-- Functions in order that share no address. -/
def Apart (ss : List Span) : Prop := ss.Pairwise fun s t => s.code < t.code ∧ s.code+s.size ≤ t.code

namespace Apart
variable {ss : List Span}

theorem size_eq : (ss.map Span.row).toArray.size = ss.length := by simp

theorem get (i : Nat) (lt : i < ss.length) : ((ss.map Span.row).toArray)[i]! = ss[i].row := by
  rw [getElem!_pos _ i (by simpa using lt)]
  simp

theorem sorted (h : Apart ss) : Unwind.sorted (ss.map Span.row).toArray = true := by
  simp only [Unwind.sorted,List.all_eq_true,List.mem_range,size_eq,decide_eq_true_eq]
  intro i lt
  rw [get i (by omega),get (i+1) (by omega)]
  exact Nat.le_of_lt (List.pairwise_iff_getElem.mp h i (i+1) (by omega) (by omega) (by omega)).1

/-- The search ends at the row itself. -/
theorem search (h : Apart ss) {i : Nat} (lt : i < ss.length) :
    Unwind.search (ss.map Span.row).toArray ss[i].code (ss.map Span.row).toArray.size 0 (ss.map Span.row).toArray.size = i := by
  have order := h.sorted
  have before : ∀ {j k : Nat} (jl : j < ss.length) (kl : k < ss.length), j < k → ss[j].code < ss[k].code :=
    fun jl kl lt => (List.pairwise_iff_getElem.mp h _ _ jl kl lt).1
  have := Unwind.search_spec order (pc := ss[i].code) (lo := 0)
    (fuel := (ss.map Span.row).toArray.size) (Nat.sub_le _ _) (by rw [size_eq]; omega) (Nat.le_refl _)
    (by
      rw [get 0 (by omega)]
      rcases Nat.eq_zero_or_pos i with e | e
      · subst e; exact Nat.le_refl _
      · exact Nat.le_of_lt (before (by omega) lt e))
    (fun j a b => absurd b (by omega))
  simp only at this
  obtain ⟨inside,low,high⟩ := this
  replace inside := Nat.lt_of_lt_of_eq inside size_eq
  generalize Unwind.search _ _ _ _ _ = k at *
  rw [get k inside] at low
  rcases Nat.lt_trichotomy k i with g | g | g
  · have := high i g (by rw [size_eq]; exact lt)
    rw [get i lt] at this
    exact absurd this (Nat.lt_irrefl _)
  · exact g
  · exact absurd (before lt inside g) (Nat.not_lt.mpr low)

theorem lookup (h : Apart ss) {s : Span} (mem : s ∈ ss) : Unwind.lookup (ss.map Span.row).toArray s.code = s.row := by
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
  unfold Unwind.lookup
  rw [h.search lt,get i lt]

theorem alone (h : Apart ss) {s : Span} (mem : s ∈ ss) : Compare.alone (ss.map Span.row).toArray s.code s.size = true := by
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
  unfold Compare.alone
  simp only [h.search lt]
  simp only [size_eq,Bool.or_eq_true,decide_eq_true_eq]
  by_cases last : ss.length ≤ i+1
  · exact .inl last
  · right
    rw [get (i+1) (by omega)]
    exact (List.pairwise_iff_getElem.mp h i (i+1) lt (by omega) (by omega)).2

end Apart

/-- A table with a row for each record finds all of them. -/
theorem found_of_apart (c : Case) {ss : List Span} (apart : Apart ss) {ds : List (Described × Nat)}
    (rows : ∀ x ∈ ds, ∃ code, Listing.codeOf c x.1 = some code ∧ ⟨code,x.1.size,x.2⟩ ∈ ss) :
    Listing.found c (ss.map Span.row).toArray ds = true := by
  simp only [Listing.found,Bool.and_eq_true,List.all_eq_true]
  refine ⟨apart.sorted,fun ⟨d,a⟩ mem => ?_⟩
  obtain ⟨code,is,row⟩ := rows _ mem
  simp only at is row
  have some_ : (ss.map Span.row).toArray.size ≠ 0 := by
    rw [Apart.size_eq]
    intro e
    rw [List.length_eq_zero_iff.mp e] at row
    cases row
  simp only [is,Option.any_some,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨⟨some_,apart.lookup row⟩,apart.alone row⟩

/-- The condition for `--eh-frame-hdr`, from the bytes that the file has. -/
theorem indexed_of_tabled {c : Case} (machine : c.view.machine = .x86) {s : Relr.Mapping.Segment}
    (segment : c.view.segments.find? (·.kind == 0x6474e550) = some s) {p frames : Nat} (loaded : c.near s.vaddr s.filesz = some p) {ss : List Span}
    (room : 12+8*ss.length ≤ s.filesz) (table : Unwind.Tabled c.bytes p s.vaddr frames (ss.map Span.row)) (apart : Apart ss)
    {ds : List (Described × Nat)} (rows : ∀ x ∈ ds, ∃ code, Listing.codeOf c x.1 = some code ∧ ⟨code,x.1.size,x.2⟩ ∈ ss) :
    Listing.indexed c ds = true := by
  simp only [Listing.indexed,Unwind.unwind_tabled machine segment loaded (by simpa using room) table,found_of_apart c apart rows,Bool.or_true]

#print axioms found_of_apart
#print axioms indexed_of_tabled
end SystemLink.Stages
