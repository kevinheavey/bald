import LinkReferenceDynamicRuntimeCallbacks

/-! Under any valid loader schedule, both direct startup routines
still have the checked stack adjustments, call instructions, padding
and return. Call fields are in increasing execution order. -/
namespace LinkReference.Dynamic.RuntimeCompare.Crt
open Relr.Store (read)
open Relr.Dynamic.Runtime (Call)
open LinkObjects.StartupAudit (nops complete_words)
open TlsCompare (initial)

variable {b : ByteArray} {v : View} {tag f g p i : Nat}

theorem fromTag (ok : Checked v tag) (mem : f ∈ (trace v tag).fields) :
    ∃ p, v.obj.dir.ts.lookup tag = some p ∧ Body v tag p (trace v tag) := by
  unfold Checked at ok
  split at ok
  · simp [ok.2] at mem
  · exact ⟨_,by assumption,ok⟩

theorem ordered (ok : Checked v tag) (one : (trace v tag).fields[i]? = some f)
    (two : (trace v tag).fields[i+1]? = some g) : f+4 < g := by
  obtain ⟨p,_,_,_,_,_,_,_,_,aligned,_⟩ := fromTag ok (List.mem_iff_getElem?.mpr ⟨_,one⟩)
  have lt := (List.getElem?_eq_some_iff.mp two).1
  have mem : (f+4,g-1) ∈ gaps (first v tag p) (trace v tag) := by
    apply List.mem_iff_getElem?.mpr
    refine ⟨i+1,?_⟩
    apply List.getElem?_zip_eq_some.mpr
    constructor
    · simp [one]
    rw [List.getElem?_append_left (by simpa using lt)]
    simp [two]
  have le : f+4 ≤ g-1 := (aligned _ mem).1
  omega

end LinkReference.Dynamic.RuntimeCompare.Crt
