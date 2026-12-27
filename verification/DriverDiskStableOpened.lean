import DriverDiskStable
import DriverProtectPair
import DriverFramesPairExample

/-! Open the returned file itself in both modes. The symbol table is
observable through the ELF reader even though the loader views agree. -/
namespace LinkReference.Equivalence.DriverDiskStable
open CoreLink LinkEvaluate DriverGnuDomain DriverPositiveExample DriverStripPair
open DriverOpenPair (Raw)
open DriverStripParity.Controls (paths)
open SystemLink.Meaning (File)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

attribute [local cbv_opaque] rebuilt
attribute [local cbv_eval] rebuilt_size rebuilt_bytes rebuilt_extract

theorem viewVisible : SystemLink.View.read visible .x86 PC.image.startup = .ok PC.view := by
  cbv

/-- Resolve the displacement at its virtual address through the load
map read from the finished bytes. The target is the callee's section. -/
def Opened (b : ByteArray) : Prop :=
  ∃ f, File.open b PC.places.startup = .ok f ∧ f.bytes = b ∧ f.view = PC.view ∧
    {PC.case with file := f}.leads 0x401003 = PC.case.home (1,1) 0 ∧
    PC.case.home (1,1) 0 = some 0x401008 ∧ f.view.unwind f.bytes = none

theorem opened (r : DriverStripPair.Request) : Opened (output r) := by
  have own : Opened PC.own := by
    obtain ⟨_,target,_,leads,_⟩ := PC.code
    exact ⟨PC.opened,PC.opens_own,PC.file_is,rfl,leads.trans target.symm,target,
      DriverFramesPair.Example.pair.2.2.2.2.1⟩
  have full : Opened visible := by
    have read : SystemLink.View.read visible .x86 PC.places.startup = .ok PC.view := by
      rw [PC.startup_same]; exact viewVisible
    unfold Opened File.open
    split
    · rename_i v eq
      cases Except.ok.inj (eq.symm.trans read)
      refine ⟨_,rfl,rfl,rfl,?_,PC.code.2.1,by rfl⟩
      rw [PC.code.2.1]
      decide_cbv
    · rename_i e eq
      cases eq.symm.trans read
  cases r
  · exact full
  · exact own
  · exact full
  · exact own

def observe (d : Files) (args : List String) :=
  (referenceFor inv d args).bind fun b => (DriverStripPair.inspect b).toOption

def request (strip : Bool) : DriverStripPair.Request := if strip then .stripped else .plain

structure Stable (d : Files) (strip : Bool) : Prop where
  domain : Domain d (argv strip paths)
  history :
    (do
      let s ← inv.interpret (argv strip paths)
      let j ← s.job.retained
      pure (j.finish.strip,j.given) : Snapshot _).run d =
        .ok (if strip then .all else .nothing,DriverStripParity.history strip)
  inputs : go (System.opened (command (request strip))) d =
    .ok (DriverRouteEvidence.Witness.src,DriverRouteEvidence.Witness.o1,PC.inputs)
  selected : AsksSystemFor inv d (argv strip paths) PC.program
  unique : ∀ p, AsksSystemFor inv d (argv strip paths) p → p = PC.program ∧ ¬ Excused p
  linked : referenceFor inv d (argv strip paths) = some (output (request strip))
  shown : Shows PC.program (output (request strip))
  loader : Opened (output (request strip))
  symbols : observe d (argv strip paths) = some (!strip,!strip,!strip,2,62,0x401000,1)

variable {d : Files}

theorem stable (h : Raw d) (strip : Bool) : Stable d strip := by
  have member : Domain d (argv true paths) := h.domain
  have rawEq : argv strip paths = raw (request strip) := by cases strip <;> rfl
  have ask := asks (request strip) h
  have link := linksOn (request strip) h
  rw [← rawEq] at ask link
  refine ⟨DriverStripParity.toggle member strip,?_,opensOn _ h,ask,?_,link,
    reference_shows ask link,opened _,?_⟩
  · cases strip
    · exact settingsOn .plain d
    · exact settingsOn .stripped d
  · intro p hp
    have eq := DriverAuditExcused.uniqueSelection hp ask
    exact ⟨eq,eq.symm ▸ DriverExcusePair.pc32.2⟩
  · unfold observe
    rw [link]
    change (DriverStripPair.inspect (output (request strip))).toOption = _
    cases strip
    · change (DriverStripPair.inspect visible).toOption = _
      rw [present]; rfl
    · change (DriverStripPair.inspect PC.own).toOption = _
      rw [absent]; rfl

theorem onDisk (same : DriverAuditExcused.pair.Within d) :
    Stable d false ∧ Stable d true := by
  have a := same "a.o" rfl
  have b := same "b.o" rfl
  have reads : Raw d := ⟨a.1,b.1,a.2.1,b.2.1⟩
  exact ⟨stable reads false,stable reads true⟩

/-- Only conditional on the implementation satisfying the system claim.
Agreement does not require the implementation to reproduce reference bytes. -/
theorem mustLink {bald} (eqv : SystemEquivalentIfFor inv Domain bald)
    (h : Raw d) (strip : Bool) :
    ∃ out, bald d (argv strip paths) = some out ∧ Shows PC.program out := by
  have s := stable h strip
  have ok := (eqv.accepts _ _ _ s.domain s.selected (by rw [s.linked]; rfl)).resolve_right
    (s.unique _ s.selected).2
  cases answer : bald d (argv strip paths) with
  | none => rw [answer] at ok; cases ok
  | some out => exact ⟨out,rfl,(eqv.agrees _ _ _ _ _ s.domain s.selected s.linked answer).2⟩

#print axioms viewVisible
#print axioms stable
#print axioms onDisk
#print axioms mustLink
end LinkReference.Equivalence.DriverDiskStable
