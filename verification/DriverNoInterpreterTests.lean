import DriverNoInterpreterSettings
import LinkReferenceDriver
import SystemLinkReaderExamples

/-! Exercise the real command, selection and file readers. Only p_type
changes between the two files, keeping even the interpreter bytes. -/
namespace DriverNoInterpreter.Tests
open Relr.Elf SystemLink.Meaning
open CoreLink (Snapshot Files)
open LinkReference (Invocation)

private def image (kind : Nat) : ByteArray :=
  let header := ({} : Format).ident ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
    digits 8 0x4000b8 ++ digits 8 64 ++ digits 12 0 ++ digits 2 64 ++ digits 2 56 ++
    digits 2 2 ++ digits 2 64 ++ digits 4 0
  let segment := fun ty flags off size align =>
    digits 4 ty ++ digits 4 flags ++ digits 8 off ++ digits 8 (0x400000+off) ++
    digits 8 (0x400000+off) ++ digits 8 size ++ digits 8 size ++ digits 8 align
  ⟨(header ++ segment kind 4 176 8 1 ++ segment 1 5 0 193 4096 ++
    ("/lib/ld".toUTF8.push 0).toList ++ [0x31,0xff,0xb8,60,0,0,0,0x0f,0x05]).toArray⟩

private def disk : Files where
  read name := if name = "a.o" then some (ReaderExample.input 0 0) else none

private def command :=
  (Invocation.interpret (.driver "ld.bfd") ["-static","-z","noexecstack","a.o"] : Snapshot _).run disk

private def places : Places := { startup := some (0,0) }

/-- Exercise selection on a real input as well as the kernel tests below. -/
private def selects : Bool :=
  match command with
  | .error _ => false
  | .ok s =>
    match (LinkReference.System.program s.job : Snapshot _).run disk,
        File.open (image 0) places.startup, File.open (image 3) places.startup with
    | .ok p, .ok f, .ok g =>
      let c : Case := ⟨p.grown [],places,f⟩
      let other := {c with file := g}
      s.job.kind == .executable && c.options.static && c.anchored && !c.loaded &&
        c.directory && other.anchored && other.loaded && !other.directory
    | _, _, _ => false

#guard selects

private def configured : Bool :=
  match command with
  | .error _ => false
  | .ok s => s.job.kind == .executable &&
      ((LinkReference.System.settings s.job .x86 none : Snapshot _).run disk).isOk

private def reads (kind : Nat) : Bool := (File.open (image kind) (some (0,0))).isOk

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem witness : ∃ s o f, command = .ok s ∧ s.job.kind = .executable ∧
    (LinkReference.System.settings s.job .x86 none : Snapshot _).run disk = .ok o ∧
    File.open (image 0) (some (0,0)) = .ok f ∧ Launch ⟨⟨o,⟨{},#[]⟩,#[],{},[]⟩,places,f⟩ := by
  have chosen : configured = true := by decide +kernel
  unfold configured at chosen
  split at chosen
  · exact Bool.noConfusion chosen
  rename_i s cmd
  obtain ⟨kind,ok⟩ := Bool.and_eq_true_iff.mp chosen
  have k := eq_of_beq kind
  generalize hp : (LinkReference.System.settings s.job .x86 none : Snapshot _).run disk = result at ok
  cases result with
  | error => exact Bool.noConfusion ok
  | ok o =>
    have read : reads 0 = true := by decide +kernel
    unfold reads at read
    generalize hf : File.open (image 0) (some (0,0)) = file at read
    cases file with
    | error => exact Bool.noConfusion read
    | ok f =>
      refine ⟨s,o,f,cmd,k,hp,rfl,launch (settings_static (o := o) k hp) hf (by decide +kernel) ?_⟩
      intro i hi
      change i < 2 at hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide +kernel

/-- ET_EXEC and the same empty startup range still allow PT_INTERP.
Anchoring holds, but the launch is now loaded. -/
theorem interpreter (p : Selection) (exec : p.options.kind = .exec) :
    ∃ f, File.open (image 3) (some (0,0)) = .ok f ∧
      f.view.interp = some (("/lib/ld".toUTF8.push 0).toList.map UInt8.toNat) ∧
      Case.anchored ⟨p,places,f⟩ = true ∧ Case.loaded ⟨p,places,f⟩ = true ∧ ¬ NoInterp (image 3) := by
  have seen : (match File.open (image 3) (some (0,0)) with
    | .ok f => f.view.interp == some (("/lib/ld".toUTF8.push 0).toList.map UInt8.toNat)
    | .error _ => false) = true := by decide +kernel
  split at seen
  case h_2 => exact Bool.noConfusion seen
  rename_i f read
  have path := eq_of_beq seen
  refine ⟨f,read,path,anchored ?_,?_,?_⟩
  · change p.options.kind ≠ .shared
    rw [exec]; decide
  · simp [Case.loaded,Case.view,path]
  · rw [← noInterp_iff read,path]
    simp

end DriverNoInterpreter.Tests
