import LinkDemandHistory

/-! The cold summary is an OR across relocation tables. A prior bit
may be set by another object, an unused section or an unknown table.
Only successful x86-64 table scans are summarized here. -/
namespace LinkDemand
open LinkLayout

def summary (tables : List (List Nat)) :=
  tables.foldl (Mir.table true) false

def recordsSize (k : Nat) := k = 32 ∨ k = 33

theorem scan_table (ks : List Nat) (old : Bool) :
    Mir.table true old ks = true ↔ old = true ∨ ∃ k ∈ ks, recordsSize k := by
  have scan (xs : List Nat) (b : Bool) :
      xs.foldl (fun seen k => Mir.mark seen true k) b = true ↔
        b = true ∨ ∃ k ∈ xs, recordsSize k := by
    induction xs generalizing b with
    | nil => simp
    | cons k ks ih =>
      rw [List.foldl_cons,ih]
      simp only [Mir.mark, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        true_and, List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]
      simp only [recordsSize,or_assoc]
  rw [Mir.table,Bool.or_eq_true,scan]
  simp

/-- The serialized flag records exactly whether any input table contained
at least one SIZE operation, regardless of order or multiplicity. -/
theorem cache_summary (tables : List (List Nat)) :
    Mir.readFlag (Mir.writeFlag (summary tables)) = true ↔
      ∃ ks ∈ tables, ∃ k ∈ ks, recordsSize k := by
  have scan (xs : List (List Nat)) (b : Bool) :
      xs.foldl (Mir.table true) b = true ↔
        b = true ∨ ∃ ks ∈ xs, ∃ k ∈ ks, recordsSize k := by
    induction xs generalizing b with
    | nil => simp
    | cons ks rest ih =>
      rw [List.foldl_cons,ih,scan_table]
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]
  have wire (b : Bool) : Mir.readFlag (Mir.writeFlag b) = b := by cases b <;> rfl
  rw [wire,summary,scan]
  simp

theorem cold {a : Snapshot} {i : Image}
    (built : fresh a.length a.fields = some i) {tables : List (List Nat)}
    (rows : ∀ s ∈ a.sizes, ∃ ks ∈ tables, s.code ∈ ks) :
    History a (Mir.readFlag (Mir.writeFlag (summary tables))) i := by
  apply History.full built
  intro nonempty
  obtain ⟨s,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨ks,seen,has⟩ := rows s mem
  apply (cache_summary tables).mpr
  exact ⟨ks,seen,s.code,has,by unfold recordsSize SizeSite.code; split <;> simp⟩

end LinkDemand
