import TablesStage

/-! The boundary of TablesClaim for static links. A section type in the
room list is independent of a segment type in the ELF program headers. -/
namespace SystemLink.Meaning.StaticNoDynamic
open Stages

/-- The room premise of TablesClaim.sound is impossible when the arrangement
omits SHT_DYNAMIC, even if other tables have rooms. -/
theorem noRoom {a : Arrangement} {rooms : List (Nat × Room)} {segments size}
    (absent : a.sizes.lookup dynamicSection = none)
    (fit : Fits a.sizes rooms segments size = true) :
    rooms.lookup dynamicSection = none := by
  simp only [Fits,Bool.and_eq_true,beq_iff_eq] at fit
  have keys : rooms.map Prod.fst = a.sizes.map Prod.fst := fit.1.1.1.1.2
  rw [List.lookup_eq_none_iff] at absent ⊢
  intro r mem
  have found : r.1 ∈ rooms.map Prod.fst := List.mem_map_of_mem mem
  rw [keys] at found
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp found
  rw [← eq]
  exact absent s hs

/-- A valid description with no dynamic room cannot instantiate the
dynamic-only completeness field. -/
theorem excludesClaim {E L : Type} {describes : E → L → Wanted → Prop}
    {arrange : E → Option Arrangement} {e l w a}
    (desc : describes e l w) (limits : ∀ part ∈ w.limits, part.2 = true)
    (made : arrange e = some a) (absent : a.sizes.lookup dynamicSection = none)
    (write : E → L → List (Nat × Room) → ByteArray → Option ByteArray) :
    ¬ TablesClaim describes arrange write := by
  intro claim
  obtain ⟨other,same,room,_⟩ := claim.complete e l w desc limits
  cases Option.some.inj (made.symm.trans same)
  rw [absent] at room
  contradiction

/-- Even if asked for the dynamic payload, the reference gives no bytes.
At every in-bounds offset the patch succeeds and preserves the entire file,
which suffices for the exterior equality of TablesClaim.apart. -/
theorem apart {x : Image} (fixed : x.plan.options.static = true) (b : ByteArray)
    (off : Nat) (fits : off ≤ b.size) :
    x.syntheticData ".dynamic" = some ByteArray.empty ∧
    ∀ data, x.syntheticData ".dynamic" = some data → CoreLink.Patch.put b off data = .ok b := by
  have empty : x.syntheticData ".dynamic" = some ByteArray.empty := by
    simp [Image.syntheticData,Image.dynamic,fixed]
    rfl
  refine ⟨empty,fun data got => ?_⟩
  cases Option.some.inj (got.symm.trans empty)
  simp [CoreLink.Patch.put,fits,ByteArray.copySlice_eq_append,ByteArray.extract_append_extract]

#print axioms noRoom
#print axioms excludesClaim
#print axioms apart
end SystemLink.Meaning.StaticNoDynamic
