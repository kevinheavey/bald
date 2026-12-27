/-! Observations at the ordinary select(par) cut in prepare_population.
A population is viewed through the direct object of each occurrence. Names,
why records, shared objects and report rows are opaque tokens. Presence bits
stand for options whose contents are unused on this path. -/
namespace DriverEagerPopulation

structure Selection where
  live : List Bool
  order : List Nat := []
  loadOrder : Option (List Nat) := none
  loadAt : List (Nat × Nat) := []
  scriptUndefined : Option (List Nat) := none
  scriptProvided : Option (List Nat) := none
  whyRecords : List Nat := []

structure Materialized (α : Type) where
  files : List α
  dsos : List Nat
  fileIndices : List Nat
  dsoIndices : List Nat

structure Prepared (α : Type) where
  files : List α
  fileIndices : List Nat
  dsos : List Nat
  dsoIndices : List Nat
  loadOrder : Option (List Nat)
  lldMemberNames : List (Nat × α)
  crossRefIndices : Option (List Nat)
  undefined : List Nat
  scriptProvided : Option (List Nat)
  archiveCounts : List Nat
  archiveMembers : Option (List Nat)

/-- Other arguments including par, storage and output transaction are fixed
in the calls. Selection includes the resulting why_records side channel.
Provenance records presence and the has_read_order observation. -/
structure Calls (α : Type) where
  select : List α → Option Selection
  writeExtractionReports : List Bool → List Nat → Option (List Nat)
  commandLineOK : Bool
  traceReturns : List α → List Bool → Bool
  materializePreIndexed : List α → List Bool → Bool → Option (Materialized α)
  undefined : List Nat := []
  retained : Bool := false
  gcPipeline : Bool := false
  gcBackrefs : Bool := false
  closure : Bool := false
  backrefs : Bool := false
  provenance : Option Bool := none
  mapEnabled : Bool := false
  traceInputs : Option (Nat × Nat) := none
  lld : Bool := false
  lto : Bool := false
  replayed : Bool := false
  pre : Bool := false
  cacheEnabled : Bool := false
  globs : Bool := false
  crossRef : Bool := false

end DriverEagerPopulation
