import SystemLinkMachineProofs
import SystemLinkBoth
import SystemLinkGuard
import SystemLinkPltFrames
import SystemLinkPrograms
import SystemLinkArchiveProofs
import SystemLinkAroundProofs
import SystemLinkChosenProofs
import SystemLinkRetentionProofs
import LinkReferenceSystemGraph
import LinkReferenceNeededProofs
import SystemLinkDescriptorStub
import SystemLinkHost
import SystemLinkOperands
import SystemLinkProviderProofs
import SystemLinkScope
import SystemLinkScriptProofs
import SystemLinkTlsCompareProofs
import SystemLinkTlsFirst
import SystemLinkTlsProvider
import SystemLinkTlsForms
import SystemLinkTlsScope
import SystemLinkUnwindBoth
import Lean.Elab.Command

/-! No theorem about system links depends on an axiom besides Lean's own three. -/
open Lean

private def included (n : Name) : Bool := n.toString.startsWith "SystemLink"

run_cmd do
  let env ← Lean.getEnv
  let mut proofs := 0
  for (k,v) in env.constants do
    if !(v matches .thmInfo ..) then continue
    let some i := env.getModuleIdxFor? k | continue
    if !included env.header.moduleNames[i.toNat]! then continue
    proofs := proofs + 1
    for ax in ← Lean.collectAxioms k do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {k}"
  if proofs = 0 then throwError "empty audit of system links"
  logInfo m!"Audited {proofs} theorem declarations about system links"
