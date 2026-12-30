import DriverRawNoDynDirectory
import DriverRawNoDynStable
import DriverDirectInputsControls

namespace LinkReference.Equivalence.DriverRawNoDyn.Controls
open DriverGnuDomain DriverStripParity DriverDomainOpen
open DriverPositiveExample.PC (files program own)
open DriverRouteEvidence.Witness (args)
open SystemLink.Stages SystemLink.Meaning
open SystemLink (SharedFile)
open DriverNoLibraries

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A required PC32 link really produces a file. Both the observed
directory and the empty model load list pass. A single unresolved
DT_NEEDED string or a real library name fails the load check. -/
theorem positive :
    Domain files args ∧ AsksSystemFor inv files args program ∧ ¬ Excused program ∧
    referenceFor inv files args = some own ∧ Selected program ∧
    program.link.source.loads [] = true ∧
    program.link.source.loads [none] = false ∧
    program.link.source.loads [some (SystemLink.letters SystemImport.shared.soname)] = false ∧
    ∃ b w f, LinkFinish.Extends b own ∧ File.open b (Places.startup w) = .ok f ∧
      Directory f.view ∧ (Case.mk program w f).strings 1 = [] := by
  obtain ⟨d,a,ref,required⟩ := DriverGnuDomain.positive
  have h := DriverRawNoDyn.asked d a
  obtain ⟨b,ext,ok⟩ := reference_shows a ref
  obtain ⟨w,f,read,dir,none_,_⟩ := means d a ok.means
  refine ⟨d,a,required,ref,h,(loads h.libraries []).mpr rfl,?_,?_,b,w,f,ext,read,dir,none_⟩
  all_goals
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,loads h.libraries]
    simp

/-- Outside the two operands, every file can be a real shared object. -/
noncomputable def crowded : CoreLink.Files :=
  {read := fun p => if p ∈ ["a.o","b.o"] then files.read p else some SystemImport.library}

theorem extraDSO (strip : Bool) :
    crowded.read "l.so" = some SystemImport.library ∧
    SharedFile.read "l.so" "l.so" SystemImport.library = .ok SystemImport.shared ∧
    (job strip ["a.o","b.o"] >>= System.opened).run files =
      (job strip ["a.o","b.o"] >>= System.opened).run crowded ∧
    (job strip ["a.o","b.o"] >>= System.program).run files =
      (job strip ["a.o","b.o"] >>= System.program).run crowded := by
  have d : Domain files (argv true ["a.o","b.o"]) := pc
  exact ⟨rfl,SystemImport.reads_library,(stable (toggle d strip) (e := crowded)
    (fun p hp => ⟨rfl,by simp only [crowded,ite_eq_left hp]⟩)).2⟩

/-- Repeated operands get all the way through the real opening. -/
theorem repeated :
    let ps := ["a.o","b.o","a.o"]
    ∃ s o xs, (job true ps >>= System.opened).run files = .ok (s,o,xs) ∧
      Regular files s.files ∧ SystemLink.Resolved.shareds xs = [] ∧
      (System.behind (state true ps).job s o xs : CoreLink.Snapshot _).run files = .ok [] := by
  obtain ⟨s,o,xs,ok,_⟩ := DriverDirectInputs.repeatedPC32 {}
  have d : Domain files (argv true ["a.o","b.o","a.o"]) := DriverDomainOpen.Controls.member
  obtain ⟨reg,empty,behind,_⟩ := DriverRawNoDyn.opened d ok
  exact ⟨s,o,xs,ok,reg,empty,behind⟩

open DriverDomainOpen.Controls (damaged malformed) in
/-- A real supplied operand fails object decoding. Even here changing a
library parser on just that operand preserves both fields of its claim. -/
theorem malformedInput (read other : String → String → ByteArray → Option Library)
    (tables : ByteArray → Prop)
    (same : ∀ p n b, ¬ (p = "a.o" ∧ b = malformed) → other p n b = read p n b) :
    let ps := ["b.o","a.o","b.o"]
    Domain damaged (argv true ps) ∧
    (¬ ∃ result, (job true ps >>= System.opened).run damaged = .ok result) ∧
    (LibraryClaim other tables ↔ LibraryClaim read tables) := by
  obtain ⟨d,refused,_⟩ := DriverDirectInputs.malformedPC32
  refine ⟨d,refused,claim d read other tables ?_⟩
  intro p n b outside
  apply same
  rintro ⟨rfl,rfl⟩
  exact outside ⟨⟨flags,by simp [arguments,DriverDirectLibPair.entries]⟩,rfl⟩

/-- Changing only the spelling to an admissible object path cannot
admit an ET_DYN input into the domain. -/
theorem disguised (d : CoreLink.Files) (read : d.read "a.o" = some SystemImport.library) :
    path "a.o" = true ∧ ¬ Domain d (argv false ["a.o"]) := by
  refine ⟨by decide +kernel,?_⟩
  intro dom
  obtain ⟨_,_,_,b,found,raw⟩ := directOfDomain dom "a.o" List.mem_cons_self
  cases Option.some.inj (found.symm.trans read)
  simp only [regular,header,Bool.and_eq_true,beq_iff_eq,and_assoc] at raw
  obtain ⟨_,_,_,_,_,little,_,_,kind,_⟩ := raw
  have dyn := DriverDirectInputs.sharedKind.2.2.1
  rw [Relr.Elf.Format.number_little,kind] at dyn
  · contradiction
  · simp [Relr.Elf.Format.of,little]

#print axioms positive
#print axioms extraDSO
#print axioms repeated
#print axioms malformedInput
#print axioms disguised
end LinkReference.Equivalence.DriverRawNoDyn.Controls
