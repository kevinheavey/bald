import DriverAfterOptions
import CommandDriver
import DriverGnuDomainExamples

open Aeneas Aeneas.Std Result bald_args
namespace LinkReference.Equivalence.DriverAfterOptions
open DriverProductionCommand DriverGnuDomain DriverPositiveExample.PC

/-- Change just the deferred emulation error. Even a fully consumed
command now returns Err before address validation and short_version. -/
theorem rejected {σ : Type} [Foreign σ] {s : bald_args_state.ParseState (σ := σ)}
    (gnu : s.macho.ld64_syntax = false) (q : QuietTail (BaldStageCommand.parts s)) :
    linked {s with optimization.emulation_error := some "bad emulation"} 0 = ok .emulationError := by
  rw [query]
  have tokens : s.input.native_argv.tokens.val = [] := q.tokens
  have consumed : s.input.native_argv.consumed.val = 0 := q.consumed
  simp [afterOptions,gnu,tokens,consumed]

/-- Both prefixes, the same two ordered operands, and a real translated
default constructor. Instantiate the continuation with the reader state
itself, without claiming the intervening parser calls are identities. -/
theorem examples (strip : Bool) :
    let words := argv strip ["a.o","a.o"]
    Domain files words ∧
    ∃ (s : bald_args_state.ParseState (σ := Unit)) (line : Slice Str), ∃ n t,
      bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok s ∧
      List.Forall₂ CommandWords.Text line.val words ∧ invoke s line = ok (n,t) ∧
      n.val = line.val.length ∧ linked t 0 = ok (.call t false true) ∧
      linked {t with optimization.emulation_error := some "bad emulation"} 0 = ok .emulationError ∧
      linked t 1 = ok (.outside 68) := by
  intro words
  have h : Domain files (argv strip ["a.o","a.o"]) := by
    have one := DriverProductionCommand.operands callerOnly "a.o" List.mem_cons_self
    refine ⟨strip,["a.o","a.o"],rfl,by decide,by decide,?_⟩
    intro p m
    have : p = "a.o" := by simpa using m
    exact this.symm ▸ one
  obtain ⟨s,fresh⟩ := CommandDriver.begins
  obtain ⟨_,line,texts,n,t,run,all,_⟩ := invocation h fresh
  obtain ⟨_,c,q⟩ := readQuiet h fresh texts run
  exact ⟨h,s,line,n,t,fresh,texts,run,all,(direct h fresh texts run rfl).2.2.2,
    rejected c.elf.1 q,by rw [query]; rfl⟩

/-- Run the translated reader and inspect the exact call inputs. Changing
only print_version must leave the silent path. Changing only consumption
must miss the successful Parse::finish edge even though active is false. -/
private def probe (strip : Bool) : Option (Nat × Bool × Bool × Bool × Bool × Nat × Nat) :=
  match (do
    let s : bald_args_state.ParseState (σ := Unit) ← bald_args_state.ParseState.Insts.CoreDefaultDefault.default
    let line := if strip then
        [toStr "-static",toStr "-s",toStr "-z",toStr "noexecstack",toStr "-o",toStr "out",toStr "a.o"]
      else [toStr "-static",toStr "-z",toStr "noexecstack",toStr "-o",toStr "out",toStr "a.o"]
    let (n,t) ← invoke s (Slice.from line (by unfold line; split <;> simp <;> scalar_tac))
    let call ← linked t 0
    let version ← linked {t with common.print_version := true} 0
    let token ← linked {t with input.native_argv.consumed := 1#usize} 0
    ok (n,call,version,token)).match with
  | .ok (n,.call t pe linking,.outside v,.outside k) =>
      some (n.val,t.common.args.strip_all,t.elf_layout.args.control.dot_addresses,pe,linking,v,k)
  | _ => none

#guard probe false == some (6,false,false,false,true,111,90)
#guard probe true == some (7,true,false,false,true,111,90)

#print axioms rejected
#print axioms examples
end LinkReference.Equivalence.DriverAfterOptions
