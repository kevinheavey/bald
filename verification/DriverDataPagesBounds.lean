import DriverLoadPages

/-! Page ownership for the entire permission-bearing LOAD list. The
file translation uses only a size bound and the program header fields. -/
namespace DriverDataPages
open Relr Relr.Dynamic.Place CoreLink.Layout DriverLoadPages

def low (s : Load) := s.v / 4096 * 4096
def high (s : Load) := alignUp (s.v + s.mem) 4096
def before (s t : Load) := high s ≤ low t

def covers (p : Nat) (s : Load) : Bool :=
  decide (low s ≤ p ∧ p < high s)

theorem extent (s : Load) : low s ≤ s.v ∧ s.v + s.mem ≤ high s := by
  exact ⟨Nat.div_mul_le_self ..,le_alignUp ..⟩

variable {xs : List Load} {s t : Load} {base size p n : Nat}

private theorem chain (adj : ∀ q ∈ xs.zip (xs.drop 1), before q.1 q.2) :
    xs.Pairwise before := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b bs =>
      rw [List.drop_succ_cons,List.drop_zero,List.zip_cons_cons,List.forall_mem_cons] at adj
      have tail := ih adj.2
      refine List.pairwise_cons.mpr ⟨?_,tail⟩
      intro c mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact adj.1
      have ab : high a ≤ low b := adj.1
      have bc : high b ≤ low c := (List.pairwise_cons.mp tail).1 c m
      have := extent b
      unfold before
      omega

/-- Also applies to the ordinary placement walk, including loads whose
start is not page aligned. -/
theorem ofPlacement {cur : Cursor} {gs : List Group}
    (ordinary : Ordinary true gs) (ok : loads 4096 cur gs = some xs)
    (small : cur.v + (gs.map cost).sum ≤ 2^47) : xs.Pairwise before :=
  chain (placedPages ordinary ok small).2

/-- Sufficient raw bounds for linear static layouts. Sizes may span
many pages and the zero-fill part counts towards the next start. -/
structure Bounds (xs : List Load) (base size : Nat) : Prop where
  page : base % 4096 = 0
  limit : size ≤ Mapping.limit
  rows : ∀ l ∈ xs, l.v = base + l.f ∧ l.v % 4096 = 0 ∧
    l.bytes ≤ l.mem ∧ l.f + l.bytes ≤ size ∧ l.v + l.mem ≤ 2^47
  steps : ∀ q ∈ xs.zip (xs.drop 1), q.1.v + q.1.mem ≤ q.2.v

theorem Bounds.adjacent (h : Bounds xs base size) (q) (m : q ∈ xs.zip (xs.drop 1)) :
    before q.1 q.2 := by
  have start := (h.rows q.2 (List.mem_of_mem_drop (List.of_mem_zip m).2)).2.1
  have step := h.steps q m
  simp only [before,low,high,alignUp,show (4096 : Nat) ≠ 0 by decide,ite_false]
  omega

theorem Bounds.ordered (h : Bounds xs base size) : xs.Pairwise before :=
  chain h.adjacent

theorem Bounds.pages (h : Bounds xs base size) (m : s ∈ xs) :
    s.f % 4096 = s.v % 4096 ∧ s.v + s.mem ≤ 2^47 ∧ high s ≤ 2^47 := by
  have := h.rows s m
  have := h.page
  simp only [high,alignUp,show (4096 : Nat) ≠ 0 by decide,ite_false]
  omega

/-- The LOAD part of the system page test follows from these same
bounds. Other header kinds contribute only the multiplicity checks. -/
theorem Bounds.readerPages (h : Bounds xs base size) {c : SystemLink.Meaning.Case}
    (rows : c.view.segments.filter (·.kind == 1) = xs.map segment)
    (extras : ∀ k ∈ [2,7,0x6474e552], (c.view.segments.filter (·.kind == k)).length ≤ 1) :
    c.pages = true := by
  simp only [SystemLink.Meaning.Case.pages,rows,Bool.and_eq_true,List.all_eq_true,
    beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,extras⟩
  · intro r m
    obtain ⟨l,mem,rfl⟩ := List.mem_map.mp m
    have step := h.pages mem
    exact ⟨step.1,step.2.1⟩
  · intro pair m
    rw [← List.map_drop,List.zip_map] at m
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp m
    exact h.adjacent q mem

/-- Count occurrences, so even two identical matching headers would
violate the conclusion. Includes leading and trailing page slack. -/
theorem owner (order : xs.Pairwise before) (m : s ∈ xs)
    (lo : low s ≤ p) (hi : p < high s) : xs.filter (covers p) = [s] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp m with rfl | tail
    · have empty : xs.filter (covers p) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b mb
        have bound : high s ≤ low b := first b mb
        simp [covers,show ¬ low b ≤ p by omega]
      simp [covers,lo,hi] at empty ⊢
      exact empty
    · have bound : high a ≤ low s := first s tail
      have miss : covers p a = false := by simp [covers,show ¬ p < high a by omega]
      simp [miss,ih rest tail]

theorem apart (order : xs.Pairwise before) (ms : s ∈ xs) (mt : t ∈ xs) (ne : s ≠ t) :
    before s t ∨ before t s := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp ms with rfl | m <;> rcases List.mem_cons.mp mt with rfl | k
    · contradiction
    · exact .inl (first _ k)
    · exact .inr (first _ m)
    · exact ih rest m k

theorem Bounds.valid (h : Bounds xs base size) :
    Mapping.layoutOk (xs.map segment) size = true := by
  simp only [Mapping.layoutOk,List.all_eq_true,List.forall_mem_map,segment,
    bne_self_eq_false,Bool.false_or,Bool.and_eq_true]
  intro a ma
  obtain ⟨va,_,fa,sa,ha⟩ := h.rows a ma
  constructor
  · have bound := h.limit
    unfold Mapping.well
    apply decide_eq_true
    simp only [Mapping.limit] at bound ⊢
    omega
  intro b mb
  apply decide_eq_true
  by_cases eq : a = b
  · subst b
    simp
  obtain ⟨vb,_,fb,_,_⟩ := h.rows b mb
  have sep := apart h.ordered ma mb eq
  have := extent a
  have := extent b
  unfold before at sep
  right
  right
  simp only [Mapping.SeparateFiles]
  omega

/-- Every byte of a positive file-backed span has just one rounded
owner. The complete span translates in the existing ELF64 model. -/
theorem Bounds.span (h : Bounds xs base size) (m : s ∈ xs)
    (pos : 0 < n) (lo : s.v ≤ p) (hi : p+n ≤ s.v+s.bytes) :
    Mapping.mapRange (xs.map segment) size p n = some (p-base) ∧
    ∀ a, p ≤ a → a < p+n → xs.filter (covers a) = [s] := by
  have row := h.rows s m
  constructor
  · apply (Mapping.certified_iff h.valid).mpr
    refine ⟨segment s,List.mem_map_of_mem m,rfl,lo,?_,hi,?_⟩
    · change p < s.v+s.bytes
      omega
    · change s.f + (p-s.v) = p-base
      omega
  · intro a start stop
    have := extent s
    exact owner h.ordered m (by omega) (by omega)

#print axioms ofPlacement
#print axioms Bounds.readerPages
#print axioms Bounds.span
end DriverDataPages
