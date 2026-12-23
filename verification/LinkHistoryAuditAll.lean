import Lean
import LinkDeltaHistory
import LinkReferenceDynamic
import DynTlsElf
import LinkReferenceDynamicTlsBatch
import LinkReferenceDynamicTlsScope
import LinkReferenceDynamicCopy
import LinkReferenceDynamicHostIndirect
import LinkReferenceDynamicLibcObjects
import LinkDeltaFrontendProofs
import LinkGuardDynamic
import LinkGuardProofs
import LinkGuardRuntimeProofs
import LinkHistoryArchProofs
import LinkHistoryFrameProofs
import LinkHistoryNativeProofs
import LinkHistoryProofs
import LinkHistoryPlannedGuard
import LinkPatchProofs
import LinkRetainedProofs

/-! The focused checks above also ensure that named conclusions exist.
Check every imported incremental equivalence theorem, including private
helper lemmas and results outside those lists. -/
open Lean

private def included (m : Name) : Bool :=
  ["LinkDelta", "LinkGuard", "LinkHistory", "LinkPatch", "LinkRetained"].any
    (fun stem => m.toString.startsWith stem) ||
  [`LinkStoresFormat,`LinkObserved,`LinkDriver,`LinkPlacement,`LinkProduction,
    `LinkInvocation,`LinkCertificate,`LinkAudit,`LinkForward,`LinkUnwind].contains m

run_cmd do
  let env ← Lean.getEnv
  let mut count := 0
  for (k,v) in env.constants do
    if !(v matches .thmInfo ..) then continue
    let some i := env.getModuleIdxFor? k | continue
    unless included env.header.moduleNames[i.toNat]! do continue
    for ax in ← Lean.collectAxioms k do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {k}"
    count := count + 1
  if count = 0 then throwError "empty history audit"
  logInfo m!"Audited {count} theorem declarations for incremental equivalence"
