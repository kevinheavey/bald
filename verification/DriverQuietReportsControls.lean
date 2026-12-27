import DriverQuietReports

namespace DriverQuietReports.Controls
open DriverEagerPopulation Mir Aeneas.Control Aeneas.Control.Data
open Control_bald_elf_reports Control_bald_elf_symbol_trace Control_bald_timing
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- No successful observations supplied by the fixture. The nonempty
entry exercises the predicate, and the why records need no lookups. -/
private def base : Calls Nat where
  select := fun xs => some { live := allLive xs, whyRecords := [5, 7] }
  writeExtractionReports := fun _ _ => none
  commandLineOK := false
  traceReturns := fun _ _ => false
  materializePreIndexed := fun _ _ _ => none

private def flags : Flags := { entry := some "_start" }
private theorem quiet : Quiet flags := by constructor <;> rfl

theorem witness :
    Ordinary (routed flags base) [9, 4, 9] ∧
    reportCut (routed flags base) [9, 4, 9]
      { live := [true, true, true], whyRecords := [5, 7] } = some ([], none) := by
  constructor
  · apply ordinary quiet base _ [5, 7] <;> first | rfl | decide
  · apply caller_returns quiet <;> first | rfl | decide

/-- Identify the next callee without giving the I/O operation a result. -/
def nextCall (p : Program) (data : Table) (fuel : Nat) (args : Env) : Option String := do
  let (.atBlock pc, _) ← walk p data leaf fuel 0 (args, []) | none
  let writes ← data.row? pc
  writes.findSome? fun w => match w.value with
    | .call callee _ => some callee
    | _ => none

theorem force_report :
    nextCall fn_write data_fn_write 3 (reportArgs 0 true false false) =
      some "bald_output_io::write_failure_report" ∧
    nextCall fn_write data_fn_write 1 (reportArgs 1 false false false) =
      some "std::io::stdio::stdout" ∧
    nextCall fn_command data_fn_command 3 [("_1", .names ["x"]), ("_3", .bit true)] =
      some "std::io::stdio::stdout" :=
  ⟨rfl,rfl,rfl⟩

/-- Both optional counting triggers reach the counts arm. These inputs
can still return successfully in Rust, outside the quiet certificate. -/
theorem counts_arm :
    walk fn_write data_fn_write leaf 6 0 (reportArgs 0 false true false, []) =
      some (.atBlock 117, [isSomeCall]) ∧
    walk fn_write data_fn_write leaf 6 0 (reportArgs 0 false false true, []) =
      some (.atBlock 117, [isSomeCall]) :=
  ⟨rfl,rfl⟩

theorem reject_optional :
    (routed { whyExtract := some "why.txt" } base).writeExtractionReports [true] [5] = none ∧
    (routed { traceSymbols := ["x"] } base).traceReturns [9] [true] = false ∧
    (routed { timerTrace := true } base).writeExtractionReports [] [] = none :=
  ⟨rfl,rfl,rfl⟩

/-- Change one operation in the generated body while preserving the
normal successors. An extra stdout call cannot certify a quiet return. -/
theorem reject_io :
    run fn_write (data_fn_write.withRow 264 [⟨"_11", .call "std::io::stdio::stdout" []⟩])
      leaf 10 (reportArgs 0 false false false) = none := by rfl

#print axioms witness
#print axioms force_report
#print axioms counts_arm
#print axioms reject_optional
#print axioms reject_io
end DriverQuietReports.Controls
