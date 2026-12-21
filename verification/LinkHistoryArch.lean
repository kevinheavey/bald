import LinkReferenceArchLoad
import LinkReferenceAgreement

/-! Compare a relaxed instruction image to a fresh Lean link when
the plans differ by a common load bias. Recover the native placement
independently and check the fresh *plan* at it. The class excludes
layouts that need a different relaxation or an absolute fixup with
a different value. Neither file's addresses are prescribed. -/
namespace LinkHistoryArch
open LinkPlan LinkObjects LinkLayout LinkReference Relr.Elf

def field (j : Job) (l : Layout) (s : Site) := place l (oracle j.source.input) s

def parallel (j : Job) (l : Layout) (s : Site) : Prop :=
  let x := field j l s
  let y := field j (layout j) s
  x.place + target (layout j) j.start = y.place + target l j.start ∧
    x.write.bytes = y.write.bytes

instance (j : Job) (l : Layout) (s : Site) : Decidable (parallel j l s) := by
  unfold parallel
  infer_instance

def compare (p : Arch.InputPlan) (file : ByteArray) : ResultOf (Layout × ByteArray) := do
  let fresh ← p.link
  let j ← p.finish
  let (_,l) ← Arch.audit p file false
  need (decide (Mapping j l file p.arch.machine)) "different section geometry"
  need (validateAt j.source l file) "different relaxed image"
  need ((sites j.source (oracle j.source.input)).all fun s => decide (parallel j l s))
    "different entry-relative fields"
  return (l,fresh)

structure Equivalent (p : Arch.InputPlan) (file fresh : ByteArray) (j : Job) (l : Layout) : Prop where
  built : p.link = .ok fresh
  planned : p.finish = .ok j
  recovered : ∃ native, Arch.audit p file false = .ok (native,l)
  observed : Arch.Loaded p.arch j l file
  reference : Arch.Loaded p.arch j (layout j) fresh
  symbols : Agree j.source (LinkReference.observed j.source l file)
    (LinkReference.observed j.source (layout j) fresh)
  relative : ∀ s ∈ sites j.source (oracle j.source.input), parallel j l s

variable {p : Arch.InputPlan} {file fresh : ByteArray} {j : Job} {l : Layout}

theorem sound (ok : compare p file = .ok (l,fresh)) : ∃ j, Equivalent p file fresh j l := by
  obtain ⟨b,built,more⟩ := bind_read ok
  obtain ⟨plan,done,more⟩ := bind_read more
  obtain ⟨⟨actual,atFile⟩,audited,more⟩ := bind_read more
  obtain ⟨_,mapped,more⟩ := bind_read more
  obtain ⟨_,valid,more⟩ := bind_read more
  obtain ⟨_,relative,last⟩ := bind_read more
  cases last
  obtain ⟨job,made,_,encoded,_,linked⟩ := Arch.linked built
  cases Except.ok.inj (made.symm.trans done)
  have contract := (Arch.Audit.accepted audited).1
  have here := (validateAt_iff ..).mp (LinkObjects.checked valid)
  have other := (Runtime.Image.correct encoded).2
  refine ⟨_,built,done,⟨_,audited⟩,?_,linked,agree here other,?_⟩
  · exact Arch.loaded ⟨(Arch.finished done).2.2,of_decide_eq_true (LinkObjects.checked mapped),
      contract.2.2.1,contract.2.2.2.1,here⟩
  · exact fun s mem => of_decide_eq_true (List.all_eq_true.mp (LinkObjects.checked relative) s mem)

/-- This includes literals on both sides of a relaxation as well as
the instruction fields. The addresses come from the two ELF entries. -/
theorem Equivalent.read (eq : Equivalent p file fresh j l)
    {s : Site} (live : s ∈ sites j.source (oracle j.source.input)) :
    let x := field j l s
    let y := field j (layout j) s
    x.place + number fresh 24 8 = y.place + number file 24 8 ∧
      memory file x.place x.width = memory fresh y.place y.width := by
  obtain ⟨addresses,operands⟩ := eq.relative s live
  rw [eq.observed.start,eq.reference.start]
  exact ⟨addresses,(eq.observed.fields s live).2.trans
    ((congrArg (List.map some) operands).trans (eq.reference.fields s live).2.symm)⟩

end LinkHistoryArch
