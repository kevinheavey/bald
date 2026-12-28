import DriverFreshExitsObjects
import DriverFreshExitsRoutes
import DriverRouteEvidenceWitness

/-! Same object bytes and stage calls as the routes example. Select the
actual program name and take prepare_loaded, even with every cache probe
willing to accept. The trivial stages test consistency only. -/
namespace LinkReference.Equivalence.DriverFreshExits.Cases
open CoreLink (Files Snapshot)
open LinkRoutes LinkSchedule DriverRouteEvidence
open LinkShared (first second)
open LinkShared.Run (files)
open DriverWitness (passes mix follow_within)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem interpreted : (driver.interpret argv : Snapshot _).run files = .ok Witness.stateOf := by
  kernel_rfl

theorem job {j} (h : HandsFor driver files argv j) : j = Witness.j1 := by
  obtain ⟨_,_,one,_,_,_,_⟩ := h
  exact (congrArg Command.State.job (Except.ok.inj (one.symm.trans interpreted))).trans Witness.job_

theorem hands : HandsFor driver files argv Witness.j1 := by
  have h : HandsFor driver files argv Witness.stateOf.job :=
    .intro (words := argv) (by kernel_rfl) Witness.plugged interpreted Witness.given
      (by kernel_rfl) ((Invocation.matches_iff _ _ _).mpr (by kernel_rfl)) (.inr (by kernel_rfl))
  rwa [Witness.job_] at h

theorem asks : AsksSystemFor driver files argv Witness.program :=
  .intro hands ((LinkEvaluate.go_is _ _).symm.trans Witness.opens)
    ((LinkEvaluate.go_is _ _).symm.trans Witness.programs) Witness.covers Witness.within

def willing : Probe := ⟨true,true,true,true,true⟩
def cold : DriverFreshExits.State := ⟨some "/cache/out",fun _ => true,true,fun _ => willing,[.ir],[.ir],true⟩

theorem fresh : Fresh files cold where
  missing := by kernel_rfl
  output := by kernel_rfl
  left := ⟨first,by kernel_rfl,left⟩
  right := ⟨second,by kernel_rfl,right⟩

theorem allPools (p : Pool) : branch files cold Witness.j1 p = .proceed false :=
  proceeds (ordinary_guards fresh hands) p

def pick : Fn → Path
  | .prepare => ⟨[.enter .loaded (some true)],true⟩
  | f => DriverWitness.pick f

theorem schedule : Returns (route (early Witness.clean false false) (next Witness.layout))
    .link true passes :=
  ⟨40,follow_within (pick := pick) (by decide +kernel)⟩

theorem witness : DrivesFor Witness.stages driver mix Witness.here (fun _ _ => some ByteArray.empty) := by
  apply DriverFreshExits.drivesFor (on := Witness.here) (fun _ _ h => h.2)
  rintro _ ⟨rfl,_⟩ _ j o hand cover
  rw [job hand]
  obtain ⟨t,run,_,out⟩ := Witness.executes
  simp only [SystemLink.Meaning.Covers,Bool.and_eq_true,beq_iff_eq] at cover
  refine ⟨cold,.caller,Witness.layout,Witness.clean,false,true,passes,t,fresh,cover.1.symm,
    Witness.ordinary,Witness.accounted _,fun _ => rfl,?_,run,out.symm⟩
  rw [allPools]
  exact schedule

/-- -s alone cannot prevent a warm null link, a lazy patch or a patch.
The re-placement gate also checks the incremental option. -/
theorem repair_controls :
    repair true false willing = some .lazyPatch ∧
    repair true false {willing with lazyRecovery := false} = some .nullLink ∧
    repair true false {willing with lazyOK := false, nullOK := false} = some .patch ∧
    repair true (incremental Witness.j1 (request (argv ++ ["--incremental"])) false)
      ⟨false,false,false,false,true⟩ = some .replace := by decide +kernel

def changed (b : ByteArray) : Files where
  read path := if path = "b.o" then some b else files.read path

theorem warm :
    branch {files with read := fun path => if path = "/cache/out" then some first else files.read path}
      cold Witness.j1 .caller = .leave .repair := by kernel_rfl

-- Keep the first object abstract so the kernel uses its checked classification
-- without reducing the ELF reader again while checking the branch.
private theorem bitcodeInputs {fs : Files} {a : ByteArray}
    (ha : fs.read "a.o" = some a) (ea : plain a)
    (hb : fs.read "b.o" = some ⟨#[66,67,192,222]⟩) :
    inputs fs cold Witness.j1 = some [.object 0 false,.ir] := by
  have paths : Witness.j1.inputs.mapM operand = some ["a.o","b.o"] := by kernel_rfl
  unfold plain at ea
  unfold inputs
  rw [paths]
  simp [ha,hb,ea]
  kernel_rfl

theorem bitcode :
    branch (changed ⟨#[66,67,192,222]⟩) cold Witness.j1 .bootstrap = .leave .bitcode := by
  have noRepair : repair (loaded (changed ⟨#[66,67,192,222]⟩) cold)
      (incremental Witness.j1 (request argv) cold.eligible) (cold.probes .bootstrap) = none := by kernel_rfl
  unfold branch
  rw [noRepair,bitcodeInputs (a := first) (by kernel_rfl) left (by kernel_rfl)]
  kernel_rfl

-- In the first string table, replace the start of .text with a GCC
-- prefix. In the second object, change the first section's sh_type to
-- SHT_LLVM_DEPENDENT_LIBRARIES. Both files still have ELF magic.
private def changeBytes (b : ByteArray) (off : Nat) (v : ByteArray) :=
  b.extract 0 off ++ v ++ b.extract (off + v.size) b.size

#guard eager (changeBytes first (0x20a + 10) ".gnu.lto_".toUTF8) == some .ir
#guard eager (changeBytes second 132 ⟨#[4,76,255,111]⟩) == some (.object 0 true)

theorem input_controls :
    eager ⟨#[66,67,192,222]⟩ = some .ir ∧
    eager ⟨#[222,192,23,11]⟩ = some .ir ∧
    gcc (".gnu.lto_.symtab.1".toList.map Char.toNat) = true ∧
    gcc (".gnu.offload_lto_.opts".toList.map Char.toNat) = true ∧
    originalIR (population [.object 0 true] [.ir] []) = true ∧
    retained [.object 0 false,.object 1 false] true = true ∧
    retained [.member] true = true ∧
    retained [.member] false = false := by decide +kernel

theorem errors :
    (⟨[.enter .loaded (some false)],false⟩ : Path) ∈ early Witness.clean false false .prepare ∧
    (⟨[.enter .raw (some true)],true⟩ : Path) ∉ early Witness.clean false false .prepare ∧
    (⟨[.foreign],false⟩ : Path) ∈ early Witness.clean true false .prepare ∧
    (⟨[.foreign],false⟩ : Path) ∉ early Witness.clean false false .prepare := by decide

#print axioms asks
#print axioms fresh
#print axioms allPools
#print axioms witness
#print axioms bitcode
#print axioms warm
#print axioms repair_controls
#print axioms input_controls
#print axioms errors
end LinkReference.Equivalence.DriverFreshExits.Cases
