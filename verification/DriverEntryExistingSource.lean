import DriverEntryExistingMir

/-! Source drift checks for the projection. Run from the repository root or verification/ with the two MIR paths.
These are checks on the reached Rust text, not an extractor. -/
namespace LinkReference.Equivalence.DriverEntryExisting.Source
def check : IO Unit := do
  let crates : System.FilePath := if ← System.FilePath.isDir "crates" then "crates" else "../crates"
  let driver ← IO.FS.readFile (crates / "bald-elf-driver/src/lib.rs")
  let memory ← IO.FS.readFile (crates / "bald-elf-memory/src/lib.rs")
  let policy ← IO.FS.readFile (crates / "bald-output-policy/src/memory.rs")
  let output ← IO.FS.readFile (crates / "bald-output-prepopulate/src/lib.rs")

  unless driver.contains r#"    let deferred = defer_layout_prepopulate(args.common.inputs.len());
    let mut layout_prepopulate = if deferred { None } else { start_preparation()? };
    let sizes = |index| runtime.primed_sizes.and_then(|primed| primed.priced(&args.common.inputs, index));
    let mut expanded = expand_inputs(par, input_context, args, input_estimate.prefer_known_len, &sizes)?;"# do
    throw (IO.userError "setup source changed near driver")
  unless driver.contains "args.common.strip_debug || args.common.strip_all ||" do
    throw (IO.userError "setup source changed near driver")
  unless memory.contains "if inputs < 1024 || bald_pool_topology::linux_hybrid_host()" do
    throw (IO.userError "setup source changed near memory")
  unless memory.contains r#"    if let Ok(metadata) = std::fs::symlink_metadata(output)
        && ((inputs.len() >= 64 && metadata.len() >= 512 << 20) || (inputs.len() < 256 && metadata.len() >= 32 << 20))
    {
        let len = usize::try_from(metadata.len().min(8 << 30)).unwrap_or(usize::MAX & !4095);
        let workers = if len < 512 << 20 { 4 } else { 16 };"# do
    throw (IO.userError "setup source changed near memory")
  unless memory.contains r#"        let defer = inputs.len() >= 256 && defer_output_until_inputs(link_workers);
        if let Some(prepared) = start_scheduled_preparation(
            output_transaction,
            output,
            (len, len),
            workers,
            (false, strip_debug, !incremental),
            (link_workers, defer),
        )? {
            return Ok(Some(prepared));
        }"# do
    throw (IO.userError "setup source changed near memory")
  unless policy.contains "if workers > 4 && bytes >= 512 << 20 && foreground == 16 && full_smt_host() { 4 } else { workers }" do
    throw (IO.userError "setup source changed near policy")
  unless memory.contains r#"    } else if strip_debug {
        LayoutPrepopulate::start_stripped
    } else {
        LayoutPrepopulate::start
    };
    start(transaction.staging(), output, span, workers, allow_tmpfs, compares)"# do
    throw (IO.userError "setup source changed near memory")

  -- Fallthrough after no advice or an Ok(None).
  unless memory.contains "if inputs.len() >= 200 && estimated_input_bytes.is_some_and" do
    throw (IO.userError "setup source changed near memory")
  unless memory.contains r#"if !path.extension().is_some_and(|extension| extension == "a") {
                    return bytes;
                }"# do
    throw (IO.userError "setup source changed near memory")
  unless policy.contains "compact_archive_min_bytes: 160 << 20," do
    throw (IO.userError "setup source changed near policy")
  unless policy.contains "giant_min_inputs: 200," do
    throw (IO.userError "setup source changed near policy")
  unless policy.contains r#"if inputs < self.giant_min_inputs {
            return None;
        }"# do
    throw (IO.userError "setup source changed near policy")
  unless memory.contains r#"let Some(mib) = gc_sections.then(|| moderate_gc_prepopulate_mib(inputs, primed)).flatten() else {
                return Ok(None);
            };"# do
    throw (IO.userError "setup source changed near memory")

  -- Inventory all propagating exits, including both guard acquisitions.
  let body := (((output.splitOn "fn start_impl(")[1]?.getD "").splitOn "pub fn finish(").headD ""
  unless (body.splitOn "\n").filterMap (fun line =>
    if line.contains "?" || line.contains "Err(" || line.contains "bail!" then
      some line.trimAscii.toString else none) ==
  ["let change = bald_output_stage::cleanup::WorkingFileGuard::new()?;",
   "let change = bald_output_stage::cleanup::WorkingFileGuard::new()?;",
   "Err(_) => Ok(None),", "let metadata = file.metadata()?;",
   r#".map_err(|e| int_context(e, "existing output exceeds address space"))?"#] do
    throw (IO.userError "setup source changed near body")
  unless body.contains r#"let Ok(file) = OpenOptions::new().read(true).write(true).open(path) else {
                    return Ok(None);
                };"# do
    throw (IO.userError "setup source changed near body")
  unless body.contains r#"if std::fs::rename(path, &working).is_err() {
                    drop(change);
                    return Self::fresh(staging, path, working, (len, limit), workers, (mode, allow_tmpfs, compares));
                }"# do
    throw (IO.userError "setup source changed near body")
  unless body.contains r#"let Ok(map) = (unsafe { options.map_mut(&file) }) else {
            cleanup();
            return Ok(None);
        };"# do
    throw (IO.userError "setup source changed near body")
end LinkReference.Equivalence.DriverEntryExisting.Source

open LinkReference.Equivalence.DriverEntryExisting
open LinkReference.Equivalence.DriverEntryExisting.Mir

def main (args : List String) : IO Unit := do
  Source.check
  let [on,off] := args | throw (IO.userError "expected checked and unchecked MIR")
  for (mode,path) in [(true,on),(false,off)] do
    let text ← IO.FS.readFile path
    unless matchesText mode text do throw (IO.userError s!"setup MIR mismatch in {path}")
    for (a,b) in [("Shl(const 32_u64", "Shl(const 31_u64"),
        ("symlink_metadata::<&Path>(copy _6)", "symlink_metadata::<&Path>(copy _5)"),
        ("Option::<LayoutPrepopulate>::None","Option::<LayoutPrepopulate>::Some")] do
      if matchesText mode (text.replace a b) then
        throw (IO.userError s!"accepted mutation of {a} in {path}")
