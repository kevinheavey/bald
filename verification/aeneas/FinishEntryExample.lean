import FinishEntry
import FinishEntryCases

/-! Entry points of four programs: a definition of its own, a missing one, and one in a shared library. -/
open Aeneas Aeneas.Std Result
open bald_layout_assign_finish bald_layout_assign_finish.bald_resolve_types FinishEntryCases
namespace FinishEntryExample

/-- A global with this definition, and how strongly its name is used. -/
def named (d : Definition) (strong : Std.U32) : Global (σ := Unit) := { (by blank : Global (σ := Unit)) with «def» := d, strong }

/-- Where the program calls a function of a library. -/
def stub : core.ops.function.FnOnce Unit DynamicSource (Option Std.U64) := ⟨fun _ _ => ok (some 9#u64)⟩

theorem starts (lld : Bool) : entry.defined stub (named .LinkerDefined 1#u32) 7#u64 lld () = ok (some 7#u64) :=
  FinishEntry.own ⟨by simp [named],by simp [named],by simp [named]⟩

theorem nameless (lld : Bool) : entry.defined stub (named .WeakUndef 1#u32) 7#u64 lld () = ok none := FinishEntry.missing rfl rfl

/-- The entry can be a function of a library: GNU mode starts at its stub. -/
theorem stubbed : entry.defined stub (named (.Dynamic 1#u32 0#u8 0#u64 false) 1#u32) 7#u64 false () = ok (some 9#u64) :=
  (FinishEntry.library rfl).1

#print axioms starts
#print axioms nameless
#print axioms stubbed
end FinishEntryExample
