import DriverScanPrepareExtractProof

namespace LinkReference.Equivalence.DriverScanPrepareExtract

private def ordinary : List File := [⟨0,false⟩,⟨62,false⟩]

/-- Observe all policy arguments through a distinguishing builder. -/
private def observe (call : Call) : List UInt8 :=
  if call = ⟨.defaultSet,0,false,true,true⟩ then [32,2]
  else if call = ⟨.defaultSet,0,false,false,true⟩ then [32,1]
  else [255]

theorem exercised :
    scanPrepare observe ordinary true {} =
      some ⟨.defaultSet,[32,2],false,true,false⟩ ∧
    scanPrepare observe ordinary true { dynamicWeak := some false } =
      some ⟨.defaultSet,[32,2],false,true,false⟩ ∧
    scanPrepare observe ordinary true { dynamicWeak := some true } =
      some ⟨.defaultSet,[32,1],true,false,false⟩ ∧
    interposes false true 32 = true ∧ interposes true true 32 = false := by
  rw [prepare observe ordinary none rfl,prepare observe ordinary (some false) rfl,
    prepare observe ordinary (some true) rfl]
  decide

/-- Distinguish IFUNC-only symbol demand from interposition. Neither
a fixed absolute nor a weak-only entry requires symbol resolution. -/
theorem differentNeeds :
    ((scanPre observe ordinary true {} false true true false none).bind
      (fun c => perFile c false)) = some (false,[false,false,false,false,true],false) ∧
    ((scanPre observe (ordinary ++ [File.mk 62 true]) true {} false true true false none).bind
      (fun c => perFile c false)) = some (false,[false,false,true,false,true],false) ∧
    ((scanPre observe ordinary true { dynamicWeak := some true } false true true false none).bind
      (fun c => perFile c false)) = some (false,[false,false,true,false,false],true) := by
  rw [firstScan observe ordinary none rfl,firstScan observe (ordinary ++ [File.mk 62 true]) none rfl,
    firstScan observe ordinary (some true) rfl]
  decide

/-- These are outside this control slice. none is not a linker error. -/
theorem outside :
    scanPrepare observe ordinary false {} = none ∧
    scanPrepare observe ordinary true { memtag := true } = none ∧
    scanPrepare observe ordinary true { pieLoader := true } = none ∧
    scanPrepare observe ordinary true { shared := true } = none ∧
    scanPrepare observe ordinary true { lld := true } = none ∧
    scanPrepare observe ordinary true { pie := true } = none ∧
    scanPrepare observe (⟨40,false⟩ :: ordinary) true {} = none := by decide

theorem lookupControls :
    exportLookup false true true = none ∧
    exportLookup false true false = none ∧
    exportLookup true false true = none ∧
    exportLookup false false false = some .cache ∧
    exportLookup false false true = some .batch := by decide

/-- Distinguish the copied context, its error sink and the saved result.
An error from scan_file survives the nonempty retained-message path. -/
private def probe : ScanCall (Except Nat Bool) :=
  fun _ _ held report diagnostics =>
    if held then .error (if report && diagnostics then 7 else 8) else .ok report

theorem warningControls (c : Common × X86) :
    perFileWithWarnings probe c false false true true = .ok false ∧
    perFileWithWarnings probe c false true true false = .error 7 ∧
    scanHeld probe c false true false true true = .error 8 := by
  exact ⟨rfl,rfl,rfl⟩

theorem filterControls :
    (scanPreWithWarnings observe ordinary true {} false true true false none true true).map
      Prod.snd = some (true,true) ∧
    (scanPreWithWarnings observe ordinary true {} false true true false none true false).map
      Prod.snd = some (false,true) ∧
    (scanPreWithWarnings observe ordinary true {} false true true false none false true).map
      Prod.snd = some (false,false) := by
  rw [firstScanWithWarnings observe ordinary none rfl,firstScanWithWarnings observe ordinary none rfl,
    firstScanWithWarnings observe ordinary none rfl]
  exact ⟨rfl,rfl,rfl⟩

#print axioms lookupControls
#print axioms warningControls
#print axioms filterControls

#print axioms exercised
#print axioms differentNeeds
#print axioms outside
end LinkReference.Equivalence.DriverScanPrepareExtract
