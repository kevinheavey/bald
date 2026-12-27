import DriverDomainNamesSelection
import DriverStaticOpenFinish

/-! Unwinding for regular GNU objects and a static writer without PT_GNU_EH_FRAME.
Input names rule out registration starts. The separate check of the program
headers rules out even an unreadable search table. -/
namespace LinkReference.Equivalence.DriverFramesPair
open SystemLink SystemLink.Meaning SystemLink.Stages DriverGnuDomain

def RegularInputs (p : Selection) : Prop :=
  ∀ o ∈ p.link.source.files, regular o.bytes = true

def NoHeader (b : ByteArray) : Prop :=
  (LinkReference.segments b).find? (·.kind == 0x6474e550) = none

theorem absent {disk args p extra} (ask : AsksSystemFor inv disk args p)
    (raw : RegularInputs p) (allowed : p.allows extra = true) :
    DriverFileNoFrames.Absent (p.grown extra) := by
  obtain ⟨src,base⟩ := DriverDomainNames.selected ask raw
  exact DriverDomainNames.grown src base allowed

/-- Both observations concern the very file opened at the writer's places.
No assumption about the frame-header option or the record count is needed. -/
theorem opened {p : Selection} {w : SystemLink.Meaning.Places} {b : ByteArray} {f : File}
    (inputs : DriverFileNoFrames.Absent p) (headers : DriverOpenStatic.Headers b)
    (start : ∃ a, w.startup = some (a,a)) (missing : NoHeader b)
    (read : File.open b w.startup = .ok f) :
    f.view.unwind f.bytes = none ∧
    (∀ x ∈ (⟨p,w,f⟩ : Case).present, Frames.named ((⟨p,w,f⟩ : Case).data x.1) = false) ∧
    Delivers .unwinding ⟨p,w,f⟩ := by
  unfold NoHeader at missing
  refine ⟨?_,fun _ mem => DriverFileNoFrames.absent_present (c := ⟨p,w,f⟩) inputs mem,
    DriverFileNoFrames.opened inputs headers start ?_ read⟩
  · obtain ⟨a,eq⟩ := start
    rw [eq] at read
    obtain ⟨g,ok,_,_,segments,_⟩ := headers.opened a
    cases Except.ok.inj (ok.symm.trans read)
    unfold View.unwind
    rw [segments,missing]
    rfl
  · intro _ s found
    exact absurd (missing.symm.trans found) (by simp)

open LinkRoutes (Calls)
open DriverStaticOpenFinish (StaticWrite)

/-- Recover the final header stage from a successful write. The input
obligation is on selection alone, before any writer has run. -/
theorem owes {i : Between} {c : Calls i.types}
    {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}
    (gnu : m.invocation = inv) (staticWrite : StaticWrite c m)
    (inputs : ∀ disk args p, Linked m disk args p → RegularInputs p)
    (missing : ∀ disk args p extra kept x t l b,
      Ready (driven c) m disk args p extra kept x t l →
      (driven c).write x t l = some b → NoHeader b) :
    Owes (driven c) m .unwinding := by
  intro disk args p extra kept x t l b f ready wrote _ read
  have linked := ready.chose.linked
  have ask := linked.2.1
  rw [gnu] at ask
  have noneNamed := absent ask (inputs _ _ _ linked) ready.chose.allowed
  obtain ⟨image,old,len,size,applied,rewritten,last⟩ := DriverOpenStatic.written wrote
  obtain ⟨fields,start⟩ := staticWrite.headers _ _ _ _ _ _ _ _ image old b ready
    (size.symm ▸ len) (size.symm ▸ applied) rewritten last
  have headers : DriverOpenStatic.Headers b :=
    ⟨fields,staticWrite.extent _ _ _ _ _ _ _ _ _ ready len⟩
  exact (opened (w := m.places t l) noneNamed headers start
    (missing _ _ _ _ _ _ _ _ _ ready wrote) read).2.2

#print axioms opened
#print axioms owes
end LinkReference.Equivalence.DriverFramesPair
