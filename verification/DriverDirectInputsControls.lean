import DriverDirectInputs
import DriverDirectLibPairControls

/-! Kernel-checked controls on the static GNU PC32 snapshot. -/
namespace LinkReference.Equivalence.DriverDirectInputs
open DriverPositiveExample.PC DriverGnuDomain DriverStripParity
open DriverRouteEvidence.Witness (args)
open DriverDomainOpen DriverDirectLibPair DriverNoLibChoice
open SystemLink.Meaning SystemLink.Stages
open SystemLink (Machine SharedFile ObjectFile)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Exercise the claim boundary on the live cross-file relocation.
A report augmented with one real DSO soname fails on the same selection. -/
theorem pc32 (c : Chosen) (extra : List Section) :
    Domain files args ∧ AsksSystemFor inv files args program ∧
    referenceFor inv files args = some own ∧ ¬ Excused program ∧
    program.link.source.libraries = #[] ∧ program.link.source.outside = [] ∧
    LibraryRow (DriverDirectLibPair.pair c) (program.grown extra) ∧
    ¬ LibraryRow {DriverDirectLibPair.pair c with libraries := [SystemImport.shared.soname]} (program.grown extra) := by
  obtain ⟨member,ask,ref,required⟩ := DriverGnuDomain.positive
  obtain ⟨libs,outside,row⟩ := asked member ask (DriverDirectLibPair.pair c) extra
  obtain ⟨_,_,_,_,_,_,_,_,empty,_⟩ := DriverDirectLibPair.positive c extra
  refine ⟨member,ask,ref,required,libs,outside,row.mpr empty,?_⟩
  rw [(asked member ask _ extra).2.2]
  simp

/-- Repeated input reaches the end of System.opened even though duplicate
definitions can prevent a successful program. The last input is read from
the original snapshot and gets a fresh ordinal. -/
theorem repeatedPC32 (c : Chosen) :
    ∃ s o xs, (job true ["a.o","b.o","a.o"] >>= System.opened).run files = .ok (s,o,xs) ∧
      SystemLink.Resolved.shareds xs = [] ∧
      (report files s c).files = [("a.o",0),("b.o",0),("a.o",1)] ∧
      (report files s c).libraries = [] ∧
      ∃ f : SystemLink.ObjectFile, xs[2]? = some (.object f) ∧
        f.path = "a.o" ∧ files.read "a.o" = some f.bytes := by
  have member : Domain files (argv true ["a.o","b.o","a.o"]) := Controls.member
  have reads := (batch_iff Controls.member Controls.full).mp ⟨_,Controls.opened⟩
  obtain ⟨⟨s,o,xs⟩,ok⟩ := (opens_iff member).mpr reads
  obtain ⟨_,_,_,none,_⟩ := opening member ok
  obtain ⟨_,_,_,ids,_,empty,atIndex⟩ := ordered member ok c
  obtain ⟨f,atI,path,read,_⟩ := atIndex 2 (by decide)
  refine ⟨s,o,xs,ok,none,?_,empty,f,atI,path,read⟩
  rw [ids]
  simp [Chosen.numbered,Std.HashMap.getD_insert]

/-- The domain alone does not guarantee a batch. The corrupted alignment
blocks opening while leaving the shared-file probes empty. -/
theorem malformedPC32 :
    let ps := ["b.o","a.o","b.o"]
    Domain Controls.damaged (argv true ps) ∧
    (¬ ∃ result, (job true ps >>= System.opened).run Controls.damaged = .ok result) ∧
    ∃ s, (job true ps >>= fun j => j.read).run Controls.damaged = .ok (s,none) ∧
      s.files.filterMap (probe Controls.damaged) = [] := by
  let ps := ["b.o","a.o","b.o"]
  have member : Domain Controls.damaged (argv true ps) := by
    refine ⟨true,ps,rfl,by decide,by decide,?_⟩
    have d := directOfDomain (disk := Controls.damaged) (strip := true)
      (paths := ["a.o","b.o"]) (DriverGnuDomain.pair Controls.stillRegular)
    simpa [ps,and_comm,and_left_comm,and_assoc] using d
  obtain ⟨s,ok,_,empty,_⟩ := probes member
  refine ⟨member,?_,s,ok,empty⟩
  intro success
  let es : List Entry := [("b.o",{}),("a.o",{}),("b.o",{})]
  obtain ⟨_,batch⟩ := (batch_iff (xs := es) (strip := true) (disk := Controls.damaged)
    member Controls.full).mpr ((opens_iff member).mp success)
  unfold es at batch
  rw [Controls.refused] at batch
  cases batch

/-- ELF and EM_X86_64 alone do not exclude the library reader. The
import fixture is ET_DYN and cannot be decoded as a regular object. -/
theorem sharedKind :
    SystemLink.isElf SystemImport.library = true ∧
    Machine.ofFile SystemImport.library = some .x86 ∧
    (Relr.Elf.Format.of SystemImport.library).number SystemImport.library 16 2 = 3 ∧
    SharedFile.read "l.so" "l.so" SystemImport.library = .ok SystemImport.shared ∧
    ∀ f, ObjectFile.read "l.so" SystemImport.library ≠ .ok f := by
  obtain ⟨_,machine,kind,_⟩ := SharedFile.read_exact SystemImport.reads_library
  unfold Machine.ofFile at machine
  have fmt := List.find?_some machine
  simp only [Bool.and_eq_true,beq_iff_eq] at fmt
  unfold Machine.read at kind
  rw [fmt.1] at kind
  refine ⟨by kernel_rfl,by kernel_rfl,kind,SystemImport.reads_library,?_⟩
  intro f ok
  rw [(DriverNoLibraries.relocatable ok).2] at kind
  contradiction
#print axioms sharedKind
#print axioms pc32
#print axioms repeatedPC32
#print axioms malformedPC32
end LinkReference.Equivalence.DriverDirectInputs
