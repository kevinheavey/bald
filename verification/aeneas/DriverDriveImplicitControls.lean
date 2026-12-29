import DriverDriveImplicitRun

namespace LinkReference.Equivalence.DriverDriveImplicit
open Aeneas.Control Data
open Control_bald_args_script Control_bald_fast_relink_probe Control_bald_elf_driver

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Two distinct raw units, an occupied prepopulate slot, different
common and ELF records, and a live cache. -/
private def pair : Entry Nat Nat String Nat Nat :=
  ⟨17,23,none,none,[],[6,7],["a.o","b.o"],4096,some 37,41,some "cache"⟩

theorem reachable : original pair =
    some (pair, (17,23), ["a.o","b.o"], some "cache") :=
  originalArgs pair ⟨rfl,rfl,rfl⟩

/-- A changed Replay constructor must fail even with the same outer
Result, same discriminator tests and same edges. -/
private def changedReplay := data_fn_replay.withRow 7
  [⟨"_13", .construct "bald_args_implicit_directives::Replay" (some 1) []⟩,
   ⟨"_0", .construct "core::result::Result<bald_args_implicit_directives::Replay, anyhow::Error>"
     (some 0) [.move "_13" .other]⟩]

theorem rejectReplay : replayPath changedReplay true false = false ∧
    replayPath data_fn_replay true true = false ∧
    mutatePath data_fn_mutate true bindings true = false := by decide +kernel

/-- Keep the same function and operands except for the two mutable
borrows passed into implicit_script_args_mut. -/
private def swapped := data_fn_scripts.withRow 14
  [⟨"_32", .other "&(*(*_2).common)"⟩,
   ⟨"_33", .other "&two-phase-mut (*(*_2).elf)"⟩,
   ⟨"_35", .other "&mut (*_3).scripts"⟩,
   ⟨"_34", .other "&two-phase-mut (*_35)"⟩,
   ⟨"_31", .call "bald_args_script::implicit_script_args_mut"
     [.move "_32" .other, .move "_34" .other, .move "_33" .other]⟩]

theorem rejectScripts : scriptsPath swapped false true false = false ∧
    scriptsPath data_fn_scripts false true true = false ∧
    vetoPath data_fn_veto true = false ∧ removeSide data_fn_mark true true = false :=
  by decide +kernel

/-- Swap the default and replacement closures without changing the call. -/
private def reversedViews := data_fn_scripted.withRow 0
  (((data_fn_scripted.row? 0).getD []).dropLast ++
    [⟨"_0", .call "core::option::{core::option::Option<T>}::map_or_else"
      [.move "_3" .other, .move "_6" .other, .move "_4" .other]⟩])

theorem rejectViews : scriptedPath reversedViews = false := by decide +kernel

private def refuses (t : Table) (pc : Nat) : Bool :=
  (t.row? pc).any (fun ws => ws.any (fun w => !framed w))

/-- The frame check detects the actual binding call, invalidation,
layout overwrite, discard and rename veto on the excluded arms. -/
theorem excludedSites : refuses data_fn_mutate 8 && refuses data_fn_scripts 5 &&
    refuses data_fn_scripts 24 && refuses data_fn_scripts 26 && refuses data_fn_veto 4 :=
  by decide +kernel

#print axioms reachable
#print axioms rejectReplay
#print axioms rejectScripts
#print axioms rejectViews
#print axioms excludedSites
end LinkReference.Equivalence.DriverDriveImplicit
