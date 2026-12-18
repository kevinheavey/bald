import ElfReplaceCopies
import LinkPrefilterMir

open Aeneas Aeneas.Std Result bald_elf_replace_copies.entry
namespace LinkPrefilter.Extracted

def project (p : Pinned) : Mir.Pin := ⟨p.address.val, p.room.val, p.shared⟩

def entry (e : Entry) : Nat × Option (Nat × Nat) :=
  (e.address.val, e.retired.map fun p => (p.1.val, p.2.val))

/-- The lazy alias lookup is only required to return a value when the
original pin is missing. All addresses, room sizes and flags are symbolic. -/
theorem publish {F : Type} (fn : core.ops.function.FnOnce F Unit (Option Pinned))
    (p : Option Pinned) (f : F) (a : Option Pinned)
    (lookup : p = none → fn.call_once f () = ok a)
    (goes afresh : Bool) (placed : Std.U64 × Std.U64) :
    Pinned.publish fn p f goes afresh placed ⦃ e =>
      entry e = Mir.publish (p.map project) (a.map project) goes afresh placed.1.val ⦄ := by
  rcases placed with ⟨base, space⟩
  cases p
  case' none => specialize lookup rfl; cases a
  case' some => clear lookup
  all_goals
    cases goes <;> cases afresh <;>
      simp [Pinned.publish, core.option.Option.or_else, core.option.Option.filter,
        core.option.Option.map_or, core.option.Option.map, core.option.Option.is_some_and,
        Pinned.publish.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0PinnedBool.call_once,
        Pinned.publish.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PinnedPairU64U64.call_once,
        Pinned.publish.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared3Shared0PinnedBool.call_once,
        Pinned.publish.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared0PinnedPairU64U64.call_once,
        Pinned.publish.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared0PinnedBool.call_once,
        entry, project, Mir.publish, Option.filter, *] <;>
      split <;> simp_all

#print axioms publish

end LinkPrefilter.Extracted
