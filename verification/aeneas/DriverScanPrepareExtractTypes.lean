import Std

namespace LinkReference.Equivalence.DriverScanPrepareExtract

/-- Only the observed FileRef columns. hasIfunc denotes the observation
SymbolFeatures::has_ifunc, not a claim about ELF symbol types. -/
structure File where
  machine : Nat
  hasIfunc : Bool

structure Args where
  shared : Bool := false
  lld : Bool := false
  pie : Bool := false
  pieLoader : Bool := false
  memtag : Bool := false
  dynamicWeak : Option Bool := none

/-- Which branch supplies the DSO export candidates at the lookup site. -/
inductive ExportSource where
  | cache
  | batch
  deriving DecidableEq

inductive Preemption where
  | defaultSet
  deriving DecidableEq, Repr

/-- Arguments after par, files, resolution. The builder is arbitrary,
including its behavior on the empty table. -/
structure Call where
  preemptible : Preemption
  loaderWeak : UInt8
  ignoredStrong : Bool
  switches : Bool × Bool
  deriving DecidableEq, Repr

structure Prepared where
  preemptible : Preemption
  gflags : List UInt8
  interposable : Bool
  absolute : Bool
  ifuncs : Bool
  deriving DecidableEq

structure Common where
  hidden : Bool
  deferGot : Bool
  allErrors : Bool
  flags : List UInt8
  preemptible : Preemption
  shared : Bool
  pic : Bool
  ifuncs : Bool
  interposable : Bool
  lld : Bool
  deriving DecidableEq

structure X86 where
  interposable : Bool
  publishWeak : Bool
  absolute : Bool
  pie : Bool
  noOverflow : Bool
  keepSlots : Bool
  deriving DecidableEq

/-- Projection of a scan_file call. The last four arguments are elf32,
whether the context was copied for held diagnostics, report_errors
presence and diagnostics presence. The return value is opaque. -/
abbrev ScanCall (α : Type) := Common × X86 → Bool → Bool → Bool → Bool → α

/-- Slice::chunks(256). -/
def chunks (xs : List UInt8) : List (List UInt8) :=
  if _h : xs = [] then [] else xs.take 256 :: chunks (xs.drop 256)
termination_by xs.length
decreasing_by simp; have := List.length_pos_iff.mpr _h; omega

end LinkReference.Equivalence.DriverScanPrepareExtract
