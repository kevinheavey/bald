/-! Normal-path projection for the GNU property calls in bin_finish.
Nothing compares it with the Rust any more: the script that did was
deleted on 2027-01-02, when the MIR had changed. Only the no-report, no-note
path is covered. Outside it, none means the projection stopped.

The counts below use ordinary iterator laws. Indexed parallel map
produces one Result per input. Only a nonfatal read error can enqueue
a warning, at most once per row. Sorting by position preserves the count.
With no rows, neither the diagnostic loop nor the later Result loop
executes its body. A filter over the empty iterator is empty
independently of its predicate. In particular both
the file count and the ELF class passed to append can be erased. The
former is bounded by the file count before trimming virtual COMMONs.
The latter is consulted only if the merged stack property exists. -/
namespace DriverPcMetadata.Properties

/-- The report fields encode whether the requested level differs from None. -/
structure Cet where
  pauth_report : Bool
  ibt : Bool
  force_ibt : Bool
  shstk : Bool
  report : Bool
  isa_level : Nat
  lam_u48 : Bool
  lam_u57 : Bool
  lam_u48_report : Bool
  lam_u57_report : Bool
  indirect_extern_access : Option Bool
  deriving DecidableEq

/-- Count projection for filter, filter_map and map collection.
Only the empty case is resolved. -/
def shrinking (n : Nat) : Option Nat := if n == 0 then some n else none

-- MIR projection begins
def defaults : Cet where
  pauth_report := false
  ibt := false
  force_ibt := false
  shstk := false
  report := false
  isa_level := 0
  lam_u48 := false
  lam_u57 := false
  lam_u48_report := false
  lam_u57_report := false
  indirect_extern_access := none

def forced (c : Cet) : Nat :=
  c.ibt.toNat * 1 |||
    c.shstk.toNat * 2 |||
    c.lam_u48.toNat * 4 |||
    c.lam_u57.toNat * 8

/-- Successful empty-iterator path from merge through finish_stack.
The receiver of append is Metadata::default. -/
def merge (machines : List Nat) (inputs donors stack : Nat) (c : Cet) : Option Nat := do
  guard (machines.length < 2^64)
  guard (!c.pauth_report)
  guard (!(machines.any (· == 243)))
  guard (![c.lam_u48_report, c.lam_u57_report, c.report, c.report].any id && !c.force_ibt)
  guard (donors == 0)
  let parsed := inputs
  let warnings ← shrinking inputs
  guard (warnings == 0)
  guard (parsed == 0)
  guard (forced c == 0 && c.isa_level == 0 && c.indirect_extern_access.isNone)
  let and_props := 0
  let or_and_props := 0
  let or_props := 0
  let len3 ← shrinking or_and_props
  let len4 ← shrinking and_props
  let len5 ← shrinking ((len4 + len3) + or_props)
  let len6 ← shrinking len5
  let len7 ← shrinking len6
  guard (stack == 0)
  return len7
-- MIR projection ends

/-- Every reported file count fits after adding the empty donor list.
The prefix can have any number of virtual COMMONs removed. -/
theorem bounds {files virtual contributors : Nat}
    (fit : files < 2^64) (removed : virtual ≤ files)
    (kept : contributors ≤ files - virtual) :
    files - virtual ≤ files ∧ contributors + 0 < 2^64 := by omega

theorem emptyFor (machines : List Nat) (fit : machines.length < 2^64)
    (ordinary : machines.any (· == 243) = false) :
    merge machines 0 0 0 defaults = some 0 := by
  simp [merge,fit,ordinary,defaults,forced,shrinking,guard]

theorem empty : merge [62,62] 0 0 0 defaults = some 0 :=
  emptyFor _ (by decide) rfl

theorem controls :
    forced {defaults with ibt := true} = 1 ∧
    merge [62,62] 0 0 0 {defaults with ibt := true} = none ∧
    merge [62,62] 0 0 0 {defaults with report := true} = none ∧
    merge [62,62] 0 0 0 {defaults with isa_level := 1} = none ∧
    merge [62,62] 0 0 0 {defaults with indirect_extern_access := some true} = none ∧
    merge [62,62] 1 0 0 defaults = none ∧ merge [62,62] 0 1 0 defaults = none ∧
    merge [62,62] 0 0 1 defaults = none := by decide

#print axioms bounds
#print axioms emptyFor
#print axioms empty
#print axioms controls

end DriverPcMetadata.Properties
