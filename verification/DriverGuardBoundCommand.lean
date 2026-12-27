import DriverDirectLibPairCommand
import DriverRouteFresh

/-! Reference intake for stripped GNU direct commands. The guard model in
DriverRouteFresh uses literal words. Check the corresponding option tests
on the actual argv, including every operand. -/
namespace LinkReference.Equivalence.DriverGuardBound
open CoreLink (Files Snapshot)
open DriverGnuDomain DriverStripParity DriverDomainOpen
open DriverFreshExits (request)
open DriverRouteFresh (previousLibrary)
open LinkEvaluate
reach target from DriverDirectLibPairCommand in LinkReference.Equivalence.DriverDirectLibPair

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev command (ps : List String) := (state true ps).job

variable {fs : Files} {ps : List String}

private theorem excludes {p : String} (ok : path p = true) (w : String)
    (dash : w.toList.head?.any Char.isAlphanum = false) (ne : w ≠ "") :
    p.startsWith w = false := by
  simp only [path,Bool.and_eq_true] at ok
  have first := ok.1.2
  rw [String.startsWith_string_eq_false_iff]
  rintro ⟨tail,e⟩
  rw [← e] at first
  cases hw : w.toList with
  | nil => exact ne (by simpa using hw)
  | cons c cs =>
    rw [hw] at first dash
    exact Bool.false_ne_true (dash.symm.trans first)

private theorem avoids {p w : String} (ok : path p = true)
    (dash : w.toList.head?.any Char.isAlphanum = false) : p ≠ w := by
  simp only [path,Bool.and_eq_true] at ok
  rintro rfl
  exact Bool.false_ne_true (dash.symm.trans ok.1.2)

theorem switches (h : Domain fs (argv true ps)) :
    request (argv true ps) = none ∧ previousLibrary (argv true ps) = false ∧
    (argv true ps).contains "--xosegment" = false ∧
    (argv true ps).contains "--branch-to-branch" = false ∧
    (argv true ps).contains "--optimize-bb-jumps" = false := by
  have clean : ∀ p ∈ ps, path p = true := fun p hp => (directOfDomain h p hp).1
  clear h
  induction ps with
  | nil => decide +kernel
  | cons p ps ih =>
    obtain ⟨a,b,c,d,e⟩ := ih (fun q hq => clean q (.tail _ hq))
    have hp := clean p List.mem_cons_self
    have step : request (argv true (p :: ps)) = request (argv true ps) := by
      change request (p :: ps) = request ps
      unfold request
      rw [List.foldl_cons]
      split <;> first | rfl | exact False.elim (avoids hp (by decide) rfl)
    refine ⟨step.trans a,?_,?_,?_,?_⟩
    · change previousLibrary (p :: ps) = false
      change previousLibrary ps = false at b
      unfold previousLibrary at *
      simp [avoids (w := "--in-implib") hp (by decide),
        excludes hp "--in-implib=" (by decide) (by decide),b]
    all_goals
      change (p :: ps).contains _ = false
      rw [List.contains_cons]
      rw [beq_eq_false_iff_ne.mpr (Ne.symm (avoids hp (by decide)))]
      first | exact c | exact d | exact e

theorem operands (paths : List String) :
    (command paths).inputs.mapM DriverFreshExits.operand = some paths := by
  change (paths.map item).mapM DriverFreshExits.operand = _
  induction paths with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons,List.mapM_cons,ih]; rfl

theorem reference (h : Domain fs (argv true ps)) :
    HandsFor inv fs (argv true ps) (command ps) ∧
    ∃ src o, ((command ps).read : Snapshot _).run fs = .ok (src,none) ∧
      src.files = arguments (DriverDirectLibPair.entries ps) ∧
      (System.target src : Snapshot _).run fs = .ok .x86 ∧
      (System.settings (System.yielding (command ps)) .x86 none : Snapshot _).run fs = .ok o ∧
      o.machine = .x86 ∧ o.script = none ∧ o.static = true := by
  obtain ⟨src,read,m,files⟩ := DriverDirectLibPair.sources h
  rw [exactJob h] at read
  change ((command ps).read : Snapshot _).run fs = _ at read
  have arch := target h m files
  constructor
  · refine .intro (words := argv true ps) (s := state true ps)
      (by rw [expansion h]; rfl) ?_ (by rw [parsed h]; rfl) ?_ rfl
      ((gnuMatches h _).mpr rfl) (.inr ?_)
    · intro p mem
      rcases List.mem_append.mp mem with opt | file
      · change p ∈ ["-static","-s","-z","noexecstack","-o","out"] at opt
        simp only [List.mem_cons,List.not_mem_nil,or_false] at opt
        rcases opt with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      · have hp := (directOfDomain h p file).1
        simp [excludes hp "-plugin-opt" (by decide) (by decide),
          excludes hp "--plugin-opt" (by decide) (by decide)]
    · change ∀ o ∈ history true, o ∉ unshared
      decide +kernel
    · unfold System.takes
      split
      · exact System.snap_ok.mpr ⟨_,read,System.snap_ok.mpr ⟨_,arch,rfl⟩⟩
      · rename_i no
        exact absurd rfl no
  · refine ⟨src,_,read,files,arch,rfl,rfl,rfl,rfl⟩

#print axioms switches
#print axioms reference
end LinkReference.Equivalence.DriverGuardBound
