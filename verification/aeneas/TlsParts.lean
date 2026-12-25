import BaldStageSited
import LinkReferenceOrigin
import Batteries.Tactic.OpenPrivate

/-! The parts of a target are thread-local exactly if they are in its list of thread-local parts. Ordinary links have none: the reference
refuses thread-local sections there. -/
namespace BaldStage
open LinkObjects LinkPlan LinkReference LinkResolve

private theorem runtime_kinds {r : Request} {x : Frames.Audit.Input} (prepared : Frames.Audit.prepare r = .ok x) :
    (∀ p ∈ x.tls, isTls p.flags = true) ∧ ∀ p ∈ x.job.parts, isTls p.flags = false := by
  obtain ⟨⟨j,files⟩,_,rest⟩ := bind_read prepared
  dsimp only at rest
  simp only [List.partition_eq_filter_filter] at rest
  split at rest <;>
  · obtain ⟨_,_,rest⟩ := bind_read rest
    obtain ⟨_,_,rest⟩ := bind_read rest
    simp only [pure,Except.pure,Except.ok.injEq] at rest
    subst rest
    exact ⟨fun p mp => (List.mem_filter.mp mp).2,fun p mp => by simpa using (List.mem_filter.mp mp).2⟩

theorem Selects.kinds {d : Demand} {t : Target} (h : Selects d t) :
    (∀ p ∈ t.tls, isTls p.flags = true) ∧ (t.tls ≠ [] → ∀ p ∈ t.job.parts, isTls p.flags = false) := by
  cases h with
  | ordinary _ _ => exact ⟨fun p mp => by simp [Target.tls] at mp,fun ne => absurd (by simp [Target.tls]) ne⟩
  | runtime mode prepared => exact ⟨(runtime_kinds prepared).1,fun _ => (runtime_kinds prepared).2⟩

open private inputMask from LinkObjects in
/-- An ordinary link refuses SHF_TLS. -/
private theorem refused {b f} {s : Relr.Elf.Objects.Section} (ok : validFlags .reference b f s = true) : isTls s.flags = false := by
  have ok : (s.flags &&& inputMask .reference b s) = s.flags := by
    simp only [validFlags,Bool.and_eq_true,beq_iff_eq] at ok; exact ok.2
  have mask : inputMask .reference b s &&& 0x400 = 0 := by
    unfold inputMask
    simp only [show (ReadMode.reference == .runtime) = false from rfl,show (ReadMode.reference == .picRuntime) = false from rfl,Bool.or_self,
      Bool.false_eq_true,ite_false]
    split <;> decide
  unfold isTls
  rw [← ok,Nat.and_assoc,mask,Nat.and_zero]; rfl

private theorem read_plain {idx b f md s p extra} (ok : readPart idx b .reference f md s = .ok (some (p,extra))) : isTls s.flags = false := by
  unfold readPart partFrom at ok
  split at ok
  · cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok
  obtain ⟨_,types,_⟩ := bind_read ok
  have types := checked types
  simp only [Bool.and_eq_true] at types
  exact refused types.1.1.2

/-- **The code and data of a target have no thread-local parts.** -/
theorem Selects.unthreaded {d : Demand} {t : Target} (h : Selects d t) : ∀ p ∈ t.job.parts, isTls p.flags = false := by
  by_cases ne : t.tls = []
  swap
  · exact h.kinds.2 ne
  cases h with
  | ordinary _ resolved =>
    intro p mem
    have mem := (List.mem_filter.mp mem).1
    obtain ⟨_,_,_,_,_,_,_,_,_,made,_⟩ := resolved
    obtain ⟨_,_,made⟩ := bind_read made
    obtain ⟨_,_,made⟩ := bind_read made
    obtain ⟨_,_,made⟩ := bind_read made
    obtain ⟨job,parsed,made⟩ := bind_read made
    obtain ⟨_,_,made⟩ := bind_read made
    cases made
    rcases (parse_origin parsed).2.2 p mem with ⟨c,_,rfl⟩ | ⟨_,_,_,_,_,_,_,_,_,flags,_,⟨_,_,_,_,read,_⟩,_⟩
    · unfold commonPart
      dsimp only
      split <;> decide
    · rw [flags]; exact read_plain read
  | runtime mode prepared => exact (runtime_kinds prepared).2

#print axioms Selects.kinds
#print axioms Selects.unthreaded
end BaldStage
