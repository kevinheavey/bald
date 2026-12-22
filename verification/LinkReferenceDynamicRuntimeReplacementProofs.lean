import LinkReferenceDynamicRuntimeBindings

/-! Give the runtime-only suffix its own physical files without
changing the direct providers or allocating any TLS module there. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application
open Relr.Elf Relr.Dynamic

private theorem replaced {xs ys zs : List ByteArray} (extra : ys ≠ [])
    (h : replaceRuntime xs ys = .ok zs) :
    zs = ys ∧ ∃ a b, identities ys = .ok a ∧ identities xs = .ok b ∧ a.Perm b := by
  simp only [replaceRuntime,List.isEmpty_eq_false_iff.mpr extra,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨a,ha,h⟩ := LinkObjects.bind_read h
  obtain ⟨b,hb,h⟩ := LinkObjects.bind_read h
  obtain ⟨_,ok,h⟩ := LinkObjects.bind_read h
  cases h
  exact ⟨rfl,a,b,ha,hb,by simpa [need] using ok⟩

private theorem suffix (xs ys : List ByteArray) :
    ((snapshots xs ys).drop xs.length).map Source.bytes = ys := by
  rw [List.map_drop,snapshots,List.map_map]
  change (((xs ++ ys).indexedFrom 0).map Prod.snd).drop xs.length = ys
  rw [List.indexedFrom_map_snd,List.drop_left]

/-- When an alternate runtime suffix is present, every byte comes
from that suffix. Its files may be supplied in any order. -/
theorem runtimeReplaced {x : Subject} {b : ByteArray} {p : Pair x b}
    (a : Agreement p) (more : (original x).direct.length < a.inputs.length) :
    let extra := a.inputs.drop (original x).direct.length
    a.other.direct = (original x).direct ∧
    a.other.modules.map (·.name) = (original x).modules.map (·.name) ∧
    runtimeOnly a.other = extra ∧
    ∃ ns ms, identities extra = .ok ns ∧ identities (runtimeOnly (original x)) = .ok ms ∧
      ns.Perm ms := by
  have used : a.inputs ≠ [] := by intro e; simp [e] at more
  have extra : a.inputs.drop (original x).direct.length ≠ [] := by
    intro e
    exact Nat.not_le_of_lt more (by simpa [Nat.sub_eq_zero_iff_le] using congrArg List.length e)
  have h := a.supplied
  simp only [supply,List.isEmpty_eq_false_iff.mpr used,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨ds,_,h⟩ := LinkObjects.bind_read h
  obtain ⟨_,ok,h⟩ := LinkObjects.bind_read h
  obtain ⟨_,ms,h⟩ := LinkObjects.bind_read h
  obtain ⟨fs,chosen,h⟩ := LinkObjects.bind_read h
  obtain ⟨eq,ids⟩ := replaced extra chosen
  have size : ds.ordinary.length = (original x).direct.length - ds.modules.length := by
    simp [need] at ok
    exact ok.2
  have modules : ds.modules.map (·.name) = (original x).modules.map (·.name) := by
    simpa [need] using ms
  rw [← Except.ok.inj h]
  refine ⟨rfl,modules,?_,ids⟩
  dsimp only [runtimeOnly]
  rw [← size,suffix,eq]

end LinkReference.Dynamic.RuntimeCompare.Application
