import ShortLazyCommand
import ShortLazyExamples
import ShortCheckDynamic
import ShortDynamicProofs
import ShortReadProofs
import ShortHashProofs
import ShortLateProofs
import ShortScriptProofs
import ShortNamedProofs
import ShortPresentProofs
import ShortRequestExamples
import ShortRequestProofs
import ShortLoaderExample
import ShortExportExample
import ShortCopyExample
import ShortDecodeProofs
import ShortAgreeProofs
import Lean.Elab.Command

/-! No theorem about the short description depends on an axiom besides Lean's own three. -/
open Lean

run_cmd do
  let env ← Lean.getEnv
  let mut proofs := 0
  for (k,v) in env.constants do
    if !(v matches .thmInfo ..) then continue
    let some i := env.getModuleIdxFor? k | continue
    if !env.header.moduleNames[i.toNat]!.toString.startsWith "Short" then continue
    proofs := proofs + 1
    for ax in ← Lean.collectAxioms k do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {k}"
  if proofs = 0 then throwError "empty audit of the short description"
  logInfo m!"Audited {proofs} theorem declarations about the short description"
