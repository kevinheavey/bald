import DriverRawEligibility

/-! Numeric premises of BaldStage.Sized using portable 32-bit bounds.
Extra disk entries are irrelevant to the command, but Sized quantifies
over the entire disk. State the additional limits separately. -/
namespace LinkReference.Equivalence.DriverRawEligibility
open CoreLink (Files Snapshot)
open DriverGnuDomain DriverGuardBound
open DriverProductionGuards

variable {fs : Files} {ps : List String}

private theorem byteSum (ws : List String) (ok : ∀ w ∈ ws, w.utf8ByteSize ≤ 255) :
    (ws.map fun w => 2 + w.utf8ByteSize).sum ≤ 257 * ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have head := ok w List.mem_cons_self
    have rest := ih (fun q hq => ok q (.tail _ hq))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

def CommandBounds (ws : List String) : Prop :=
  2 * ws.length ≤ 2^32 - 1 ∧
  (ws.map fun w => 2 + w.utf8ByteSize).sum ≤ 2^32 - 1 ∧
  ∀ w ∈ ws, w.utf8ByteSize + 64 < 2^31

theorem Ordinary.words (h : Ordinary fs ps) :
    (CoreLink.Command.expand .gnu 16 (argv true ps) : Snapshot _).run fs =
      .ok (argv true ps) ∧ CommandBounds (argv true ps) := by
  have short := bounded h.domain
  have ok : ∀ w ∈ argv true ps, w.utf8ByteSize ≤ 255 := by
    intro w hw
    rcases List.mem_append.mp hw with flag | name
    · have flags : ["-static","-s","-z","noexecstack","-o","out"].all
          (fun s => decide (s.utf8ByteSize ≤ 255)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp flags w flag)
    · exact (h.file name).1
  have total := byteSum _ ok
  refine ⟨?_,by omega,by omega,fun w hw => ?_⟩
  · rw [expandPlain .gnu 15 (responseFree h.domain)]; rfl
  · have := ok w hw
    omega

def Fits (p : String) (b : ByteArray) : Prop :=
  p.utf8ByteSize ≤ 4096 ∧ b.size ≤ 2^32 - 1 ∧
  ∀ src : String, b = src.toByteArray → (ScriptSource.libraryWords src).isSome → src.utf8ByteSize ≤ 2^20

def Extra (fs : Files) (ps : List String) : Prop :=
  ∀ p, p ∉ ps → ∀ b, fs.read p = some b → Fits p b

theorem Ordinary.disk (h : Ordinary fs ps) (extra : Extra fs ps) :
    ∀ p b, fs.read p = some b → Fits p b := by
  intro p b read
  by_cases named : p ∈ ps
  · obtain ⟨short,found,_,ok,_⟩ := h.file named
    cases Option.some.inj (found.symm.trans read)
    refine ⟨by omega,Nat.le_of_lt ok.notHuge,fun src eq _ => ?_⟩
    rw [← String.size_toByteArray,← eq]
    exact ok.small
  · exact extra p named b read

/-- Absence of a configured path is stronger than a failed cache read.
In particular the strategy cannot hand out even an inputs-only recorder. -/
theorem Ordinary.cacheFree (h : Ordinary fs ps) (s : DriverFreshExits.State)
    (off : s.cache = none) (policy : Cache.Policy) (only : Bool) :
    let args := argv true ps
    let j := command ps
    gcSections args = false ∧ j.gc = false ∧
    DriverFreshExits.loaded fs s = false ∧
    Cache.layout (Cache.initial s j args policy) policy = false ∧
    (Cache.recorder fs s j args policy).1 = none ∧
    Cache.record (Cache.recorder fs s j args policy).1 only = false := by
  obtain ⟨gc,job⟩ := DriverProductionGuards.switches h.domain
  obtain ⟨_,layout,_,record⟩ := Cache.disabled h.domain s policy only
  refine ⟨gc,job,?_,layout,?_,record⟩
  · rw [DriverFreshExits.loaded,off]; rfl
  · unfold Cache.recorder Cache.handles
    rw [off]
    simp only [Cache.session,Option.isSome_none,Bool.false_and,Bool.false_eq_true,ite_false]
    repeat' first | rfl | split

#print axioms Ordinary.words
#print axioms Ordinary.disk
#print axioms Ordinary.cacheFree
end LinkReference.Equivalence.DriverRawEligibility
