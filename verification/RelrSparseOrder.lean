import RelrSparse
import RelrOrderMirWire

/-!
Relate the two compiled writers on tables containing both kinds of row.
The rebuilt prefix need not have the same order as the sparse prefix.
The suffix, including symbol indices and signed addends, must agree
exactly. Read the bytes back from the result of the scheduled writes.
-/
namespace Relr.Sparse
open Dual.Compact RustTables Store FileHistory

private theorem width (r : Rela) : (RustOrder.Mir.encode r).length = 24 := by
  simpa using RustOrder.extent [r]

private theorem lead_perm {first tail all : List Rela} {k : Nat}
    (perm : (first ++ tail).Perm all) (yes : ∀ r ∈ first, RustOrder.Mir.member k r)
    (no : tail = RustOrder.rest k all) :
    first.Perm (RustOrder.lead k all) := by
  have same := perm.filter (RustOrder.Mir.member k)
  have left : first.filter (RustOrder.Mir.member k) = first := List.filter_eq_self.mpr yes
  have right : tail.filter (RustOrder.Mir.member k) = [] := by
    rw [no]
    apply List.filter_eq_nil_iff.mpr
    intro r h
    simpa [RustOrder.Mir.member, bne] using (List.mem_filter.mp h).2
  rw [List.filter_append, left, right, List.append_nil] at same
  exact same

theorem equivalent {sort : RustOrder.Mir.Sorter} (stable : RustOrder.Stable sort)
    (k : Nat) (gone : Rela → Bool) (offset capacity size : Nat) (old other new : List Rela)
    (left : ∀ r ∈ old, RustOrder.Mir.member k r)
    (right : ∀ r ∈ other, ¬RustOrder.Mir.member k r)
    (f : File) (prior : holds RustOrder.Mir.encode f offset old)
    (space : offset + capacity ≤ size)
    (fit : 24 * (survivors gone (old ++ other) ++ new).length ≤ capacity)
    (ok : ∀ r ∈ survivors gone (old ++ other) ++ new, RustOrder.Fits r) :
    let all := survivors gone (old ++ other) ++ new
    ∃ (v : Mir.Staged) (o : RustOrder.Mir.Ordered) (first : List Rela),
      Mir.stage gone (RustOrder.Mir.member k) RustOrder.Mir.encode offset capacity old other new = some v ∧
      RustOrder.Mir.new sort k all = some o ∧
      v.used = some ((RustOrder.Mir.table o).length, o.split) ∧
      first.Perm (o.records.take o.split) ∧
      ∀ s : Schedule v.writes,
        let final := store size f (s.workers ++ serial v.writes s.order)
        let bytes := read final.1 offset (RustOrder.Mir.table o).length
        final.2 ∧ RustOrder.decode bytes = some (first ++ o.records.drop o.split) ∧
          bytes.drop (24 * o.split) = (RustOrder.Mir.table o).drop (24 * o.split) ∧
          ∀ i, i < offset ∨ offset + (RustOrder.Mir.table o).length ≤ i → final.1 i = f i := by
  let all := survivors gone (old ++ other) ++ new
  obtain ⟨v, first, tail, stage, used, perm, yes, no, result⟩ :=
    publication gone (RustOrder.Mir.member k) _ width offset capacity size old other new left right f prior space fit
  have no' : tail = RustOrder.rest k all := no
  have front := lead_perm perm yes no'
  have bytes : (RustOrder.lead k all ++ RustOrder.rest k all).length = all.length :=
    (List.filter_append_perm (RustOrder.Mir.member k) all).length_eq
  refine ⟨v, _, first, stage, RustOrder.new_exact stable k all, ?_, ?_, ?_⟩
  · rw [used, front.length_eq, RustOrder.Mir.table, RustOrder.extent, bytes]
  · simpa [List.take_left] using front
  · intro s
    obtain ⟨done, wire, frame⟩ := result s
    have exactRows := RustOrder.read_back (first ++ tail) (fun r h => ok r (perm.mem_iff.mp h))
    rw [holds, perm.length_eq] at wire
    dsimp only [RustOrder.Mir.table]
    rw [RustOrder.extent, bytes, wire, List.drop_left, ← no']
    refine ⟨done, exactRows, ?_, frame⟩
    simp only [Dual.Compact.raw, List.flatMap_append]
    have cut : 24 * (RustOrder.lead k all).length = (first.flatMap RustOrder.Mir.encode).length :=
      by rw [RustOrder.extent, front.length_eq]
    rw [cut, List.drop_left, ← cut, ← RustOrder.extent, List.drop_left]

end Relr.Sparse
