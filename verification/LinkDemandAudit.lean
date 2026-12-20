import Lean
import LinkDemandSource
import LinkDemandRetry
import LinkDemandRows
import LinkDemandVisibility

/-! Guard the public conclusions and the transitive dependencies of every
theorem of the reader and repair proofs, including private helpers. -/
open Lean

private def included (n : Name) : Bool :=
  n.toString.startsWith "LinkDemand" || n == `LinkReaders || n == `LinkCoverage

run_cmd do
  let env ← Lean.getEnv
  for k in [``LinkReaders.exact_users, ``LinkDemand.coverage, ``LinkDemand.equivalent,
      ``LinkDemand.per_site, ``LinkDemand.must_revisit,
      ``LinkDemand.Planner.successful, ``LinkDemand.Planner.sound,
      ``LinkDemand.no_stale, ``LinkDemand.commits_resize, ``LinkDemand.Elf.cold_history,
      ``LinkDemand.Elf.refresh, ``LinkDemand.Elf.pending_change, ``LinkDemand.Elf.published,
      ``LinkDemand.Visibility.visible,
      ``LinkDemand.Elf.total, ``LinkDemand.Elf.different_layouts, ``LinkDemand.Elf.run_correct] do
    unless (env.find? k) matches some (.thmInfo _) do
      throwError "missing proof {k}"
  let mut state : Lean.CollectAxioms.State := {}
  let mut count := 0
  for (k,v) in env.constants do
    if !(v matches .thmInfo ..) then continue
    let some idx := env.getModuleIdxFor? k | continue
    if !included env.header.moduleNames[idx.toNat]! then continue
    count := count + 1
    let (_,next) := ((Lean.CollectAxioms.collect k).run env).run state
    state := next
    for ax in state.axioms do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {k}"
  if count = 0 then throwError "empty repair audit"
  logInfo m!"Audited {count} theorem declarations for selective repair"
