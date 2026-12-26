import DriverAuditExcused
import DriverAuditExcusedNarrow

/-! Decide the acceptance exception on a fresh static selection. This does
not presuppose an unexcused selection before a relocation edit. In particular
the selected files may contain different bytes and must be checked again. -/
namespace LinkReference.Equivalence.DriverExcusePair
open CoreLink SystemLink SystemLink.Meaning DriverPositiveExample DriverAuditExcused
open DriverRouteEvidence.Witness (args stateOf)

/-- The non-relocation bounds for plain objects without libraries or an
unwind index. The relocation count still contributes to the index bound. -/
def bounded (p : Selection) : Bool :=
  p.atoms.toList.all (fun a => !Case.mergeable a.data) &&
  (p.atoms.toList.map fun a => a.data.size * (if Case.mergeable a.data then a.data.align else 1) + a.data.align).sum < 2^30 &&
  p.atoms.size + (p.atoms.toList.map (·.data.relocs.size)).sum +
    p.link.source.globals.size < 2^31 &&
  p.link.source.libraries.toList.isEmpty && !p.options.frameHeader

theorem exact_iff {p : Selection}
    (files : ∀ f ∈ p.link.source.files, Healthy f.bytes)
    (bounds : bounded p = true) : Excused p ↔ narrow p = true := by
  simp only [bounded,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,
    Bool.not_eq_true'] at bounds
  obtain ⟨⟨⟨⟨plain,small⟩,few⟩,libs⟩,frames⟩ := bounds
  have noMerge {a} (m : a ∈ p.atoms) : Case.mergeable a.data = false := by
    simpa using List.all_eq_true.mp plain a (by simpa using m)
  refine ⟨?_,narrow_sound⟩
  intro bad
  cases bad with
  | damaged m _ h => exact False.elim ((files _ m).fit h)
  | stray m read h => exact False.elim ((files _ m).loaded read h)
  | copies h => simp [libs] at h
  | twice h => simp [frames] at h
  | many h => exact False.elim (Nat.not_le_of_lt few h)
  | mergeable _ m h => simp [noMerge m] at h
  | outside _ _ m h => simp [noMerge m] at h
  | large h => exact False.elim (Nat.not_le_of_lt small h)
  | @narrow a r rule ma mr h pos lt apart addr =>
    simp only [narrow,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,sensitive_iff]
    exact ⟨a,by simpa using ma,r,by simpa using mr,rule,h,⟨pos,lt⟩,apart,addr⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

theorem healthyPair {p : Selection} {first : ByteArray}
    (selected : p.link.source.files.toList.map (·.bytes) = [first,LinkShared.Run.two])
    (ok : Healthy first) : ∀ f ∈ p.link.source.files, Healthy f.bytes := by
  intro f m
  have mem : f.bytes ∈ p.link.source.files.toList.map (·.bytes) :=
    List.mem_map.mpr ⟨f,by simpa using m,rfl⟩
  rw [selected] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h
  · rw [h]; exact ok
  · rw [h]; exact other

/-- Recheck the actual program using the precise test. No reference
output, Bald result or baseline exclusion is needed. -/
theorem pc32 : narrow PC.program = false ∧ ¬ Excused PC.program := by
  have iff_ := exact_iff (healthyPair PC.selected relocated) (by rw [PC.program_is]; decide_cbv)
  have clear : narrow PC.program = false := by rw [PC.program_is]; decide_cbv
  exact ⟨clear,fun h => Bool.false_ne_true (clear.symm.trans (iff_.mp h))⟩

/-- The literal invocation uses just the pair. Adding arbitrary unrelated
paths cannot provide an alternative selection that excuses a refusal. -/
theorem onDisk {d : Files} (same : pair.Within d) :
    AsksSystemFor (.driver "ld.bfd") d args PC.program ∧
    referenceFor (.driver "ld.bfd") d args = some PC.own ∧
    ∀ p, AsksSystemFor (.driver "ld.bfd") d args p → ¬ Excused p := by
  have expansion : ((Invocation.driver "ld.bfd").expand args : Snapshot _).run pair =
      .ok args := by kernel_rfl
  have parse : ((Invocation.driver "ld.bfd").interpret args : Snapshot _).run pair =
      .ok stateOf := by kernel_rfl
  obtain ⟨ask,ref,_⟩ := replay (inv := .driver "ld.bfd") (raw := args) same
    (Snapshot.steady _ same expansion) (Snapshot.steady _ same parse)
    ((Invocation.matches_iff _ _ _).mpr (by kernel_rfl))
  refine ⟨ask,ref,fun p h => ?_⟩
  rw [uniqueSelection h ask]
  exact pc32.2

theorem noEscape :
    (∃ p, AsksSystemFor (.driver "ld.bfd") PC.files args p) ∧
    ∀ p, AsksSystemFor (.driver "ld.bfd") PC.files args p → ¬ Excused p := by
  have same : pair.Within PC.files := fun _ _ => ⟨rfl,rfl,rfl⟩
  obtain ⟨ask,_,all⟩ := onDisk same
  exact ⟨⟨_,ask⟩,all⟩

#print axioms exact_iff
#print axioms pc32
#print axioms onDisk
#print axioms noEscape
end LinkReference.Equivalence.DriverExcusePair
