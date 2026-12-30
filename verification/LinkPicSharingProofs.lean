import LinkPicSharing

/-! Subdividing a merge section preserves every GOT operation.
Even when several logical fields address the same bytes, a verified
physical image must include the complete field. -/
namespace LinkReference.Pic.Audit.SharingCheck
open LinkObjects LinkPlan LinkResolve Relr.Elf

variable {j q : Job} {provided : List (List Nat)} {b : ByteArray} {relax stripped : Bool} {x : Placement}

theorem expanded (ok : expand j = some q) :
    q = Entities.lower j (Entities.entries j) ∧
    Entities.Safe j (Entities.entries j) ∧ Unchanged j (Entities.entries j) := by
  simp only [expand,guard] at ok
  split at ok <;> try contradiction
  rename_i valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  exact ⟨(Option.some.inj ok).symm,valid.1.2,valid.2⟩

theorem checked_attempt (ok : attempt j provided b relax stripped = .ok x) :
    Checked j b x relax := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,check,last⟩ := bind_read more
  cases last
  exact of_decide_eq_true (checked check)

theorem audited (ok : audit j provided b relax stripped = .ok x) :
    Checked j b x relax ∨
    (Entities.Safe j (Entities.entries j) ∧ Unchanged j (Entities.entries j) ∧
      Checked (Entities.lower j (Entities.entries j)) b x relax) := by
  unfold audit at ok
  split at ok
  · rename_i found
    cases ok
    exact .inl (checked_attempt found)
  split at ok <;> try contradiction
  all_goals split at ok <;> try contradiction
  rename_i q h _
  obtain ⟨rfl,safe,kept⟩ := expanded h
  exact .inr ⟨safe,kept,checked_attempt ok⟩

theorem present (ok : Checked j b x relax) :
    Sharing.Housed j x.layout (roles j.options.sharedCode (loads b)) ∧ ∃ q, Verified q b x relax ∧
      ∀ f ∈ (image j b x relax).fields, f ∈ (image q b x relax).fields := by
  rcases ok with plain | ⟨_,_,housed,verified,fields⟩
  · exact ⟨plain.1.2.2.2.2,j,plain,fun _ m => m⟩
  · exact ⟨housed,_,verified,fields⟩

end LinkReference.Pic.Audit.SharingCheck
