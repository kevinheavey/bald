import DriverParseFrontStart
import DriverParsedStateDirect
import DriverProductionCommandScript
import Batteries.Tactic.OpenPrivate

/-! GNU parse_options from the ordinary initialized inputs through the
normal Continue return. The caller supplies the ld.bfd launch convention
and DriverParseFrontRead.before. The default, slices, read and continuation
are conclusions. In particular, the script record travels with the full
state, outside the projection in BaldStageCommand.ReadAll. -/
namespace DriverFrontJoined
open Aeneas Aeneas.Std Result bald_args
open LinkReference.Equivalence DriverProductionCommand
open DriverParseFrontRead (before line)
open DriverParsedState (State Quiet parse resumed trace FrontCalls Ops)
open BaldStageCommand (First ReadAll parts settings)
open CommandOptions (Carries)
open private texts from DriverParseFrontRead

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev paths := ["a.o", "b.o"]
abbrev raw (strip : Bool) := DriverGnuDomain.argv strip paths

theorem text (strip : Bool) :
    List.Forall₂ CommandWords.Text (line strip).val (raw strip) := by
  rw [DriverParseFrontRead.words]
  apply texts
  rw [U32.max_eq]
  cases strip <;> decide +kernel

/-- Extract the actual strip_all bit from the finishing projection. -/
theorem stripAll {strip : Bool} {s : State Unit}
    (h : Carries (scanned strip paths) (parts s)) : s.common.args.strip_all = strip := by
  have eq := congrArg LinkFinish.Options.strip h.finish
  change (if strip then LinkFinish.Strip.all else .nothing) =
    (if s.common.args.strip_all then .all else if s.common.args.strip_debug then .debug else .nothing) at eq
  cases strip <;> cases a : s.common.args.strip_all <;> cases b : s.common.args.strip_debug <;>
    simp_all only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq]

/-- Use the very same n and t from the caller. ReadAll forgets everything
except parts t and the length, so recover Quiet at t by equality of results. -/
private theorem align {strip : Bool} {s t : State Unit} {n : Usize}
    (h : DriverGnuDomain.Domain DriverPositiveExample.PC.files (raw strip))
    (first : First s before)
    (ran : bald_args_plain.words.start s before (line strip) = ok (n,t)) :
    Quiet t ∧ ReadAll (line strip) s before (parts t) ∧ Carries (scanned strip paths) (parts t) := by
  obtain ⟨b,read,c⟩ := consume h (text strip) first
  obtain ⟨rfl,_⟩ := DriverParsedState.sameRead read ran
  have letters := fun p hp => firstLetter (operands h p hp)
  obtain ⟨_,_,other,_,quiet⟩ := DriverParsedState.directRead first (text strip) letters
    (by rw [U32.max_eq]; decide)
  rw [ran,ok.injEq] at other
  cases other
  exact ⟨quiet,read,c⟩

/-- The witnesses are the default state, _57 and the state immediately
after start. Every continuation uses that state and the same input line. -/
structure Joined (strip : Bool) (s : State Unit) (n : Usize) (t : State Unit) : Prop where
  domain : DriverGnuDomain.Domain DriverPositiveExample.PC.files (raw strip)
  words : List.Forall₂ CommandWords.Text (line strip).val (raw strip)
  grammar : bald_args_parser.bald_args_pe_gnu.ParserDriver.grammar .Gnu = ok .Gnu
  flags : DriverProductionCommand.flags .Gnu .Other true false = ok (before.lld,before.gnu)
  branches : DriverParseFront.flags .Gnu = ok (false,before.lld,before.gnu)
  caller : DriverParseFrontCaller.front false before.gnu = some (26,
    DriverParseFrontCaller.driver ++ DriverParseFrontCaller.before ++
    DriverParseFrontCaller.slices ++ DriverParseFrontCaller.start)
  symbols : ∀ {σ : Type} [bald_args_parser.Foreign σ] [bald_args_parser.Calls σ],
    bald_args_parser.bald_args_script_files.symbols.before_symbols (σ := σ) none (line strip) =
      ok (line strip)
  ambiguous : DriverParseFront.BeforeAmbiguous (line strip) (line strip)
  first : First s before
  invoked : invoke s (line strip) = ok (n,t)
  ran : bald_args_plain.words.start s before (line strip) = ok (n,t)
  full : n.val = (line strip).val.length
  count : n.val = if strip then 8 else 7
  read : ReadAll (line strip) s before (parts t)
  scannedState : Carries (scanned strip paths) (parts t)
  quiet : Quiet t
  continued : ∀ (calls : FrontCalls Unit) (ops : Ops) (loaded : UInt8),
    parse calls ops loaded (raw strip) (line strip) s before =
      ok (.continued (trace loaded) (resumed t))
  cross : (resumed t).common.cross_driver_options = false
  script : (resumed t).script = t.script
  explicitScript : (resumed t).script.explicit_script = false
  defaultScript : (resumed t).script.default_script = none
  sections : (resumed t).script.script_sections = none
  targets : (resumed t).script.script_targets.val = []
  entry : (resumed t).script.script_entry = none
  startup : (resumed t).script.startup_file = none
  formats : (resumed t).script.format_events.val = []
  search : (resumed t).script.search_dirs.2 = false
  duplicates : (resumed t).elf_link.z.multiple_definitions = .Reject
  warnings : (resumed t).common.args.no_warnings = false
  staticMode : (resumed t).elf_layout.static_mode = true
  gc : (resumed t).elf_layout.args.gc_sections = false
  stripped : (resumed t).common.args.strip_all = strip
  carries : Carries (scanned strip paths) (parts (resumed t))
  asked : CommandAsked.asked (parts (resumed t)) = CommandAsked.asked (parts t)
  policy : Policy (CommandAsked.asked (parts (resumed t)))
  projectedState : settings (parts (resumed t)) (raw strip) = projected strip paths

-- Instantiate the front even when all three filesystem calls would fail.
-- The symbol slice exported by Joined is universal in those calls.
local instance : bald_args_parser.Foreign Unit := {}
local instance : bald_args_parser.Calls Unit where
  function0 _ := fail .panic
  function1 _ := fail .panic
  function2 _ _ := fail .panic

theorem joined (strip : Bool) : ∃ s n t, Joined strip s n t := by
  obtain ⟨h,_,_,grammar,branches,_,_,_,caller,_,amb,s,n,t,first,ran,full,count⟩ :=
    DriverParseFront.parseFront (σ := Unit) strip .Other true false
  have flags := (selected h).2
  have invoked : invoke s (line strip) = ok (n,t) := by
    simp only [invoke,flags,bind_ok]
    exact ran
  obtain ⟨quiet,read,c⟩ := align h first ran
  have post := DriverParsedState.carried c
  obtain ⟨explicit_,default_,sections,targets,entry,startup,formats,search⟩ := noScript first ran
  refine ⟨s,n,t,h,text strip,grammar,flags,branches,caller,?_,amb,first,invoked,ran,full,count,
    read,c,quiet,?_,rfl,rfl,explicit_,default_,sections,targets,entry,startup,formats,search,
    post.more.multiple,
    post.more.quiet.symm,post.more.leading,post.gc,stripAll post,post,rfl,policy post,projection post⟩
  · intro σ inst calls
    apply DriverParseFront.symbols
    rw [show (line strip).val = DriverParseFront.argv strip from DriverParseFrontRead.literal strip]
    exact fun x m => (DriverParseFront.ordinary strip x m).1
  · intro calls ops loaded
    exact DriverParsedState.continued calls ops loaded
      (fun p hp => firstLetter (operands h p hp)) ran (text strip).length_eq full quiet

/-- Expose the MIR handoff at the caller's actual count, LLD bit and state. -/
theorem Joined.afterRead {strip s n t} (h : Joined strip s n t)
    (calls : FrontCalls Unit) (ops : Ops) (loaded : UInt8) :
    DriverParsedState.afterRead (DriverParsedState.frontWith calls) ops .gnu before.lld
      loaded (raw strip) n.val t = .continued (trace loaded) (resumed t) := by
  have out := h.continued calls ops loaded
  rw [parse,h.ran,bind_ok] at out
  rw [← ok.injEq]
  exact out

#print axioms Joined.afterRead
#print axioms text
#print axioms stripAll
#print axioms joined
end DriverFrontJoined
