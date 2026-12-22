import LinkPicScriptAudit
import LinkPicPropertyProofs
import LinkPicRuntimeProofs

/-! Recover the same placement of inputs and generated tables from
an audited bootstrap as from a fresh link. The audit can have no
section headers or symbols at all. -/
namespace LinkReference.Pic.Audit
open LinkObjects LinkLayout Relr.Elf

variable {opts : Options} {r : Request} {b : ByteArray} {stripped : Bool}

private theorem retained {p : Plan}
    (ok : if stripped then Resident p b else p.check b = true) :
    p.dir.RuntimeHeader b ∧ Valid (p.image b) := by
  cases stripped with
  | false =>
    have file := (check_iff p b).mp ok
    exact ⟨file.1.runtimeHeader,file.2⟩
  | true =>
    obtain ⟨_,_,_,head,_,fields⟩ := (show Resident p b from ok)
    exact ⟨head,fields⟩

/-- Recover the program-table size used for script replay, the actual
manifest, and the entry reached by the relocation instructions. -/
theorem bootstrap_placed (pie : opts.pie) (ok : bootstrap opts r b stripped) :
    ∃ j relax plan fs e, input r = .ok j ∧ (relax = opts.relax ∨ relax = false) ∧
      prepare opts r = .ok ⟨plan,some fs⟩ ∧ Valid (plan.image b) ∧
      Placed j relax opts.pack plan fs b ∧
      Relr.Elf.parse b = .ok e ∧ X86.Correct b e fs plan.userEntry := by
  unfold bootstrap at ok
  split at ok
  · contradiction
  rename_i x ready
  obtain ⟨read,verified⟩ := (Bool.and_eq_true ..).mp ok
  have file : if stripped then Resident x.plan b else x.plan.check b = true := by
    cases stripped <;> simpa using read
  obtain ⟨j,relax,inputs,mode,made⟩ := prepared_pie ready pie
  simp only [produce,pie,ite_true] at made
  obtain ⟨⟨plan,fs⟩,p,done⟩ := bind_read made
  simp only [pure,Except.pure,Except.ok.injEq] at done
  subst x
  obtain ⟨header,fields⟩ := retained file
  obtain ⟨e,parsed,trace⟩ := Output.verified_machine verified (fs := fs) rfl
  exact ⟨j,relax,plan,fs,e,inputs,mode,ready,fields,pie_header_layout p header,parsed,trace⟩

/-- The TLS and unwind views of the chosen placement survive stripping.
The independent frame walk covers the ranges from that same replay. -/
theorem runtime_placed (pie : opts.pie) (ok : runtimePie opts r b stripped = .ok ()) :
    ∃ x s, Combined.prepare opts r = .ok x ∧ Combined.Placed opts r b x.ranges ∧
      Valid (x.image.plan.image b) ∧ Frames.Stream.read b x.ranges.length = .ok s ∧
      Unwind.Consistent x.ranges s.tables := by
  obtain ⟨x,s,ready,walk,file,_,verified,consistent⟩ := runtime_checked ok
  obtain ⟨header,fields⟩ := retained file
  exact ⟨x,s,ready,Combined.verified_placement pie ready header verified,fields,walk,consistent⟩

end LinkReference.Pic.Audit
