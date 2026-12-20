import LinkTargetEligible

/-! Search by the bytes returned by the actual object reader. Eligibility
and bytewise equality characterize presence for all live external uses. -/
open Aeneas Aeneas.Std Result
open LinkPlan LinkResolve LinkLayout LinkObjects Relr.Elf

namespace LinkReference.Binding
open bald_elf_replace_image
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {r : Request} {j : Job} {out : ByteArray}

theorem globals_exact (ok : prepare r = .ok j) (image : Executable j out)
    (fits : out.size ≤ Std.Usize.max) {a : Site} {k : Nat} {spelling : Bytes}
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (ext : external k) (query : k = key (spelling.val.map UScalar.val)) :
    (lookup j.source.input k).isSome ↔ ∃ g, ImageGlobal j out spelling g := by
  constructor
  · intro bound
    obtain ⟨i,sym,row,first,nm⟩ := (lookup_image ok image live named ext).mp bound
    have table := tables (readback ok image)
    obtain ⟨g,word,read,same⟩ := read_row fits table row
    obtain ⟨_,_,_,_,_,_,_,_,small⟩ := table.symbol row
    have bytes : ∀ c ∈ spelling.val.map UScalar.val, c < 256 := by
      intro c m
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact x.bv.isLt
    have eq : word = spelling := by
      rw [Slice.eq_iff]
      exact (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h))
        (same.spelling.trans (key_unique small bytes (nm.trans query)))
    subst word
    exact ⟨g,i,(Array.getElem?_eq_some_iff.mp row).choose,read,
      by rw [eligible_row ok image row same,decide_eq_true first]⟩
  rintro ⟨g,seen⟩
  obtain ⟨_,win,_⟩ := image_winner ok image fits seen
  simp [query,win]

theorem absent_image (ok : prepare r = .ok j) (image : Executable j out)
    (fits : out.size ≤ Std.Usize.max) {spelling : Bytes}
    (miss : lookup j.source.input (key (spelling.val.map UScalar.val)) = none) :
    ∀ g, ¬ ImageGlobal j out spelling g := by
  intro g present
  obtain ⟨_,win,_⟩ := image_winner ok image fits present
  rw [miss] at win
  contradiction

end LinkReference.Binding
