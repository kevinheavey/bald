import FieldSection
import ResolveMeant

/-! **The plan of a relocation is for what its symbol means.** `target_right` gives `ready_of` what it asks of `resolve_target`. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open PeLink PeLink.Meaning
namespace FieldMeant
variable {σ : Type} [Foreign σ] [Calls σ]

theorem stands_right {t : bald_pe_write_types.RelocTarget} {m : Meant} (right : ResolveMeant.Right t m) : FieldSection.Stands t m := by
  obtain ⟨rva,kind⟩ := t
  cases kind with
  | Unresolved => exact right
  | _ => cases m <;> simp_all [ResolveMeant.Right,FieldSection.Stands,Tables.value]

/-- For symbol `k` of object `j`, which means `m`. `Symbols` says that Bald's record of the symbol is that of the file, and `Placed` that its tables of
addresses are those of the layout. -/
theorem meant {x : Selected} {a : Assigned} {j k : Nat} {b : ObjectFile} {t : Symbol} {m : Meant} {d : relocations.Decide} {r : bald_coff_types.Reloc}
    (file : x.file j = some b) (row : b.symbols[k]? = some t) (means : (x.to j k).bind (a.meant x) = some m)
    (reads : ∀ s, FieldSection.Row d r s → ResolveMeant.Symbols d.object s t ∧ ResolveMeant.Placed x a d.context d.object r.symbol s j k t)
    (small : (match m with | .address v | .corrected v => v | .number n => n) < 2^32) :
    ∀ symbol target, FieldSection.Row d r symbol → bald_pe_resolve_target.resolve_target d.object symbol r.symbol d.context d.discarded_local = ok (.Ok target) →
      FieldSection.Stands target m ∧ target.rva.val < 2^32 := by
  intro s target here run
  obtain ⟨symbol,placed⟩ := reads s here
  have stands := stands_right (ResolveMeant.target_right file row symbol placed run means)
  refine ⟨stands,?_⟩
  rw [(FieldSection.stands_goal _ _ stands).1]
  exact small

#print axioms meant
end FieldMeant
