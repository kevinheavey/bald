import MachoLiveStage
import MachoLinkHandlers

/-! How the walk treats compact records (`Walked.Unwinds`). -/
open Aeneas Aeneas.Std Result bald_macho_live MachoLiveStep MachoLiveRun MachoLiveStage MachoLiveRecords
open MachoLink.Bald (Parts Walked Edged)
namespace MachoLiveUnwinds
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The edges in the graph's rows, by object. -/
def edge (g : Setting σ) (o n m : Nat) : Prop := ∃ a b row v, at_ a o n ∧ at_ b o m ∧ bald_ragged_table.RaggedTable.row g.graph.edges.local (UScalar.cast .Usize a.object) = ok row ∧
  row.val[n]? = some v ∧ b ∈ v.val

/-- **The walk follows the edges of functions, and uses the names in compact records.** The sections with these records have to be roots. -/
theorem unwinds {g : Setting σ} {parts : Nat → Option Parts} {ids : String → Name} (knows : Knows g parts ids) {marked : Ref → Prop} {referred : Name → Prop}
    (walk : ∀ n, marked n → (∀ m, Lead g n (.node m) → marked m) ∧ ∀ k, Lead g n (.name k) → referred k)
    (edges : Edged parts (edge g))
    (tables : ∀ o q n s rs x, parts o = some q → q.Compact n s rs → g.graph.objects.val[o]? = some x → ∃ t, x.sections.val[n]? = some t ∧
      bald_macho_input.MachoSection.is_section t .EhFrame = ok false ∧ bald_macho_input.MachoSection.is_section t .CompactUnwind = ok true)
    (small : ∀ o q r y, parts o = some q → q.held.rows[r]? = some y → r < 2^32)
    (roots : ∀ o q n s rs, parts o = some q → q.Compact n s rs → ∃ a, at_ a o n ∧ marked a) : (walked g parts ids marked referred).Unwinds (edge g) where
  edges := edges
  follows o n m live e := by
    obtain ⟨a, here, live⟩ := live
    obtain ⟨a', b, row, v, here', there, run, hv, mem⟩ := e
    cases at_one here here'
    refine ⟨b, there, (walk a live).1 b (.inl (.own run ?_ mem))⟩
    rw [here.2]; exact hv
  roots := roots
  names o q n s rs known table live r mem off symbolic y hy others := by
    obtain ⟨a, here, live⟩ := live
    obtain ⟨x, hx, shows_⟩ := knows.objects o q known
    obtain ⟨t, ht, plain, compact⟩ := tables o q n s rs x known table hx
    obtain ⟨t', ht', is⟩ := shows_.records n rs table.records
    cases ht.symm.trans ht'
    subst is
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    obtain ⟨z, hz, type, _⟩ := shows_.rows _ y hy
    have lt := small o q _ y known hy
    obtain ⟨rfl, rfl⟩ := here
    let i : Std.U32 := ⟨BitVec.ofNat 32 (recordOf r).number⟩
    have hi : i.val = (recordOf r).number := by
      show (BitVec.ofNat 32 _).toNat = _
      rw [BitVec.toNat_ofNat]; omega
    show referred (ids y.name)
    rw [← knows.names a.object i q y known (by rw [hi]; exact hy)]
    refine (walk a live).2 _ (.inl (.record hx ht plain compact ⟨r, hr, ?_, symbolic, z, hz, ?_, i, hi, rfl⟩))
    · show ¬ _
      intro zero
      apply off
      show r.r_address.val.toNat % 32 = 0
      omega
    · unfold external; unfold MachoLink.Read.Row.external at others; rw [← type]; exact others

#print axioms unwinds
end MachoLiveUnwinds
