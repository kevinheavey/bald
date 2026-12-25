import CommandAsked
import CommandDriver

/-! One command for which all hypotheses of `CommandAsked.options_claim` hold: a shared library from `a.o`, where `a.o` is an object
without loaded sections. So the theorem says something. The object has none because Lean's hash maps depend on the size of a word, which
the kernel doesn't know, and only loaded sections look into one. -/
open Aeneas
open LinkReference
open CoreLink (Files Snapshot)
open SystemLink.Stages (Settings)
open CommandAsked CommandClaim
namespace CommandWitness

/-- What GNU as makes of an empty file, after `objcopy -R .text -R .data -R .bss`. -/
def object : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,1,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,64,0,2,0,1,0,
  0,46,115,104,115,116,114,116,97,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩

def disk : Files := {read := fun p => if p = "a.o" then some object else none}

/-- What Clang 18 runs on Ubuntu for `clang -shared -nostdlib -Wl,-z,noexecstack -o a.so a.o`, without its search directories. -/
def command : List String :=
  ["-z","relro","--hash-style=gnu","--build-id","--eh-frame-hdr","-m","elf_x86_64","-shared","-o","a.so","-z","noexecstack","a.o"]

/-- What the Lean linker reads of the command. -/
def reading : LinkObjects.ResultOf Command.State := (Command.interpret command : Snapshot _).run disk

/-- The conditions about a job that evaluation decides. -/
def fits (j : Command.Job) : Bool :=
  j.given.all (!Equivalence.unshared.contains ·) && j.finish.icf.isNone && j.options.flavor != some .lld &&
    (!j.kind matches .executable) && j.loading.magic == .demand && j.loading.starts.isEmpty &&
    match (System.opened j : Snapshot _).run disk with
    | .ok (_,o,inputs) => match System.informed j o inputs with
      | .ok own => own.machine == .x86
      | .error _ => false
    | .error _ => false

set_option maxRecDepth 100000 in
theorem reads_command : (match reading with | .ok s => fits s.job | .error _ => false) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem expanded : (match (CoreLink.Command.expand .gnu 16 command : Snapshot _).run disk with
    | .ok words => words == command
    | .error _ => false) = true := by decide +kernel

theorem expands : (CoreLink.Command.expand .gnu 16 command : Snapshot _).run disk = .ok command := by
  have := expanded
  split at this
  · rename_i e; rw [e,eq_of_beq this]
  · cases this

/-- **All hypotheses of `CommandAsked.options_claim` hold together.** -/
theorem hypotheses : ∃ own f, Settings.Asked disk command own f ∧ BaldStage.Sized disk command ∧ Paged disk command ∧
    Handled disk command := by
  have good := reads_command
  split at good
  case h_2 => cases good
  rename_i s read
  simp only [fits,Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨⟨⟨given,icf⟩,flavor⟩,kind⟩,magic⟩,starts⟩,opened⟩ := good
  split at opened
  case h_2 => cases opened
  rename_i src o inputs opens
  split at opened
  case h_2 => cases opened
  rename_i own informed
  have hands : Equivalence.Hands disk command s.job := by
    refine .intro expands ?_ ?_ read ?_ ?_ ?_ (.inl ?_)
    · unfold Equivalence.levels; decide +kernel
    · unfold Equivalence.plugins; decide +kernel
    · intro o m shared
      have := List.all_eq_true.mp given o m
      simp [shared] at this
    · exact Option.isNone_iff_eq_none.mp icf
    · simpa using flavor
    · intro e; simp [e] at kind
  refine ⟨own,_,⟨_,_,_,_,hands,opens,informed,rfl,eq_of_beq opened⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · intro p b found
    simp only [disk] at found
    split at found
    · rename_i e
      cases found
      subst e
      exact ⟨by decide +kernel,by have : object.size = 208 := by decide +kernel
                                  rw [this]; scalar_tac⟩
    · cases found
  · intro q src found _
    simp only [disk] at found
    split at found
    · have size : object.size = 208 := by decide +kernel
      have same : src.toByteArray.size = object.size := congrArg ByteArray.size (Option.some.inj found).symm
      change src.toByteArray.size ≤ _
      rw [same,size]
      decide
    · cases found
  · intro words e
    cases expands.symm.trans e
    have all : (command.map fun w => 2 + w.utf8ByteSize).sum ≤ 2^16 := by decide +kernel
    exact ⟨by simp only [command]; scalar_tac,all.trans (by scalar_tac)⟩
  · intro j other
    obtain ⟨_,_,_,again,_,_,_,_⟩ := other
    cases read.symm.trans again
    exact ⟨eq_of_beq magic,List.isEmpty_iff.mp starts⟩
  · intro raw e
    cases expands.symm.trans e
    unfold command
    exact (Option.isSome_iff_exists.mp (by decide +kernel)).imp fun _ => CommandSpelled.of_spell

/-- So for some driver, Bald's parser returns options for this command, and they agree with those of the Lean linker. -/
theorem witnessed : ∃ (d : Driver Unit) (own : SystemLink.Options) (f : LinkFinish.Options) (s : Settings), Settings.Asked disk command own f ∧
    read d disk command = some s ∧ s.Agrees own f := by
  obtain ⟨d⟩ := CommandDriver.driver_possible
  obtain ⟨own,f,asks,sized,paged,handled⟩ := hypotheses
  obtain ⟨s,run,good⟩ := options_claim d asks sized paged handled
  exact ⟨d,own,f,s,asks,run,good⟩

#print axioms hypotheses
#print axioms witnessed
end CommandWitness
