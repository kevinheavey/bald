import DriverDirectLibPairCommand
import DriverGnuDomainPositive
import DriverDomainOpenControls
import SystemImportRead

/-! The positive PC32 command and controls for each input observation. -/
namespace LinkReference.Equivalence.DriverDirectLibPair
open DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args j1 src o1)
open DriverDomainOpen (arguments)
open SystemLink.Meaning SystemLink.Stages
open DriverNoLibChoice

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

noncomputable def pair (c : Chosen) := report files src c

-- Keep the concrete readers out of definitional equality during command and report rewrites.
private theorem runJob {disk : CoreLink.Files} {paths : List String} {j : Command.Job}
    {p : Selection} (domain : DriverGnuDomain.Domain disk (DriverGnuDomain.argv true paths))
    (jobEq : (DriverStripParity.state true paths).job = j)
    (run : (System.program j : CoreLink.Snapshot _).run disk = .ok p) :
    (DriverStripParity.job true paths >>= System.program).run disk = .ok p := by
  rw [DriverStripParity.exactJob domain,jobEq]
  exact run

/-- Each row is computed from the snapshot, independently of the settled
source. Growth may change the atoms but cannot change either check. -/
theorem positive (c : Chosen) (extra : List Section) :
    DriverGnuDomain.Domain files args ∧
    AsksSystemFor (.driver "ld.bfd") files args program ∧
    referenceFor (.driver "ld.bfd") files args = some own ∧ ¬ Excused program ∧
    o1.static = true ∧ SystemLink.Resolved.shareds inputs = [] ∧
    program.link.source.libraries = #[] ∧
    (pair c).files = (Chosen.units program).toList ∧
    (pair c).libraries = [] ∧
    (pair c).sameFiles (program.grown extra) = true ∧
    LibraryRow (pair c) (program.grown extra) := by
  obtain ⟨member,asked,success,required⟩ := DriverGnuDomain.positive
  have opened := opens
  have run := DriverPositiveExample.PC.programs
  rw [LinkEvaluate.go_is] at opened run
  have domain : DriverGnuDomain.Domain files (DriverGnuDomain.argv true ["a.o","b.o"]) := member
  have jobEq : (DriverStripParity.state true ["a.o","b.o"]).job = j1 := by kernel_rfl
  have raw := runJob domain jobEq run
  obtain ⟨s,o,xs,ok,_,_,_,static,_,shared,libs,paths,empty,row⟩ := direct domain raw c extra
  rw [jobEq,opened] at ok
  cases ok
  have names : (program.link.source.files.map (·.path)).toList = ["a.o","b.o"] := by kernel_rfl
  have units : (pair c).files = (Chosen.units program).toList := by
    rw [Chosen.units,names,List.toList_toArray]
    exact paths
  refine ⟨member,asked,success,required,static,shared,libs,units,empty,?_,row⟩
  rw [Chosen.sameFiles_iff_perm,units]
  change List.Perm _ ((Chosen.units program).toList.filter _)
  rw [Chosen.units,names,List.toList_toArray]
  apply List.Perm.of_eq
  symm
  exact List.filter_eq_self.mpr (List.all_eq_true.mp (by decide +kernel))

private theorem staticFits (p : Selection) (static : p.options.static = true) (c : Chosen) :
    c.Fits p ↔ c.sameFiles p = true ∧ c.sameLibraries p = true ∧
      c.moved p = [] ∧ c.misexported p = [] ∧ c.lost p = [] := by
  have vis : c.shown p = [] := by simp [Chosen.shown,SystemLink.exportable,SystemLink.exportedFor,static]
  simp [Chosen.Fits,Chosen.conditions,vis]

private theorem remaining (disk : CoreLink.Files) (s : ScriptSource.State) (c : Chosen)
    (p : Selection) :
    ((report disk s c).moved p = [] ∧ (report disk s c).misexported p = [] ∧
      (report disk s c).lost p = []) ↔
    (c.moved p = [] ∧ c.misexported p = [] ∧ c.lost p = []) := by
  rfl

/-- Exact remaining obligations after reading the two input fields.
The static selection also has no visibility checks. -/
theorem fits (c : Chosen) (extra : List Section) :
    (pair c).Fits (program.grown extra) ↔
      c.moved (program.grown extra) = [] ∧ c.misexported (program.grown extra) = [] ∧
      c.lost (program.grown extra) = [] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,objects,libs⟩ := positive c extra
  have st : program.options.static = true := by kernel_rfl
  rw [staticFits (program.grown extra) st,and_iff_right objects,
    and_iff_right ((row_iff _ _).mp libs)]
  exact remaining files src c (program.grown extra)

/-- For an existing report the two list checks are exactly agreement with
the byte observations, allowing file reordering and preserving ordinals.
The equivalence makes no assumption that a production selector agrees. -/
theorem existing (c : Chosen) (extra : List Section) :
    c.Fits (program.grown extra) ↔
      c.files.Perm (pair c).files ∧ c.libraries = (pair c).libraries ∧
      (pair c).Fits (program.grown extra) := by
  obtain ⟨_,_,_,_,_,_,empty,_,none,objects,_⟩ := positive c extra
  have st : program.options.static = true := by kernel_rfl
  have perm := (Chosen.sameFiles_iff_perm _ _).mp objects
  have agree : c.sameFiles (program.grown extra) = true ↔ c.files.Perm (pair c).files := by
    rw [Chosen.sameFiles_iff_perm]
    exact ⟨fun h => h.trans perm.symm,fun h => h.trans perm⟩
  rw [staticFits (program.grown extra) st,agree,exactLoads (p := program.grown extra) empty,
    none,fits]

/-- Dropping the provider on disk loses an occurrence even though the
other object is still readable. -/
def missing : CoreLink.Files where
  read p := if p = "a.o" then some first else none

theorem missingProvider (c : Chosen) (extra : List Section) :
    (report missing src c).files = [("a.o",0)] ∧
    ¬ (report missing src c).Fits (program.grown extra) := by
  have onlyFirst (disk : CoreLink.Files) {b : ByteArray} {f : SystemLink.ObjectFile}
      (read : disk.read "a.o" = some b) (parsed : SystemLink.ObjectFile.read "a.o" b = .ok f)
      (absent : disk.read "b.o" = none) : (report disk src c).files = [("a.o",0)] := by
    have path := (SystemLink.ObjectFile.read_bytes parsed).1
    simp [report,named,objectPath,read,absent,parsed,Except.toOption,path,Chosen.numbered]
  have one := onlyFirst missing (by simp [missing]) read_a (by simp [missing])
  refine ⟨one,fun h => ?_⟩
  have same : (report missing src c).sameFiles (program.grown extra) = true :=
    h _ (List.getElem_mem (l := (report missing src c).conditions (program.grown extra))
      (n := 0) (by simp [Chosen.conditions]))
  have size := ((Chosen.sameFiles_iff_perm _ _).mp same).length_eq
  rw [one] at size
  change 1 = ((Chosen.units program).toList.filter _).length at size
  have names : (program.link.source.files.map (·.path)).toList = ["a.o","b.o"] := by kernel_rfl
  rw [Chosen.units,names,List.toList_toArray] at size
  exact (by decide +kernel : 1 ≠ ((Chosen.numbered ["a.o","b.o"]).filter
    fun u => Chosen.regularPath u.1).length) size

open DriverDomainOpen.Controls in
theorem repeatedPath :
    ((arguments repeated).filterMap (objectPath files) |> Chosen.numbered) =
      [("a.o",0),("b.o",0),("a.o",1)] := by
  have reg := recover (DriverDomainOpen.directOfDomain member)
    (r := reader) (by kernel_rfl) (by kernel_rfl) opened
  rw [decoded reg]
  change Chosen.numbered ["a.o","b.o","a.o"] = _
  simp [Chosen.numbered,Std.HashMap.getD_insert]

private theorem sharedReport {disk : CoreLink.Files} {p : String} {b : ByteArray}
    {lib : SystemLink.SharedFile} (read : disk.read p = some b)
    (parsed : SystemLink.SharedFile.read p (SystemLink.named p) b = .ok lib) (c : Chosen) :
    (report disk {inputs := #[.file p {}]} c).libraries = [lib.soname] := by
  change [ScriptSource.Argument.file p {}].filterMap (probe disk) = _
  simp [probe,read,parsed,Except.toOption]

/-- Feeding a real shared file through the same projection falsifies the
library condition, independently of the other fields of the report. -/
theorem sharedInput (c : Chosen) (extra : List Section) :
    ¬ LibraryRow (report SystemImport.files {inputs := #[.file "l.so" {}]} c)
      (program.grown extra) := by
  obtain ⟨_,_,_,_,_,_,empty,_⟩ := positive c extra
  rw [row_iff,exactLoads (p := program.grown extra) empty]
  rw [sharedReport (disk := SystemImport.files) (p := "l.so") rfl SystemImport.reads_library]
  simp

open DriverDomainOpen.Controls in
theorem damagedObject :
    (System.openInputs reader (arguments [("b.o",{}),("a.o",{}),("b.o",{})]) :
      CoreLink.Snapshot _).run damaged = .error "a.o: invalid alignment of .text" ∧
    ∀ fallback lib, SystemLink.SharedFile.read "a.o" fallback malformed ≠ .ok lib :=
  ⟨refused,noSharedRead (disk := damaged) (strip := true) (paths := ["a.o","b.o"])
    (DriverGnuDomain.pair stillRegular) List.mem_cons_self rfl⟩

#print axioms damagedObject
#print axioms selection
#print axioms positive
#print axioms fits
#print axioms existing
#print axioms missingProvider
#print axioms repeatedPath
#print axioms sharedInput
end LinkReference.Equivalence.DriverDirectLibPair
