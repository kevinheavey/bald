import SystemExportFiles

/-! The options, the files and all settings of the third link. -/
namespace SystemExport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
-- Check the complete parse result once instead of evaluating its fields separately.
noncomputable abbrev parsed : ResultOf Command.State := .ok {
  job := {
    kind := .shared, inputs := [.input (.file "e.o" {})], output := "out",
    options := { start := defaultEntry, archiveMode := .gnu, flavor := some .gnu },
    gc := true, loading := { versionScript := some "v.map", output := { relro := true } },
    given := ["--shared", "--gc-sections", "--version-script", "--z", "-z noexecstack", "--output"] },
  shared := true }
theorem parsed_is : (Command.interpret args : Snapshot _).run files = parsed := by kernel_rfl
def jobOf : ResultOf Command.State → Command.Job | .ok s => s.job | .error _ => {inputs := [],output := ""}
computed j1 : Command.Job := jobOf parsed
def st (r : ResultOf (ScriptSource.State × Option String)) : ScriptSource.State := match r with | .ok s => s.1 | .error _ => {}
-- Keep the search paths as literals. The sources proof checks them all against
-- the actual read, and its projection also certifies the source state.
noncomputable abbrev src : ScriptSource.State := {
  dirs :=
    ["/usr/local/lib/x86_64-linux-gnu", "/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu",
      "/usr/lib/x86_64-linux-gnu64", "/usr/local/lib64", "/lib64", "/usr/lib64", "/usr/local/lib", "/lib", "/usr/lib",
      "/usr/x86_64-linux-gnu/lib64", "/usr/x86_64-linux-gnu/lib"]
  inputs := #[.file "e.o" {}] }
theorem sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
theorem src_is : st ((j1.read : Snapshot _).run files) = src := by
  rw [← go_is, sources]; rfl
theorem target : go (System.target src) files = .ok .x86 := by rw [go_is]; kernel_rfl
def opt (r : ResultOf SystemLink.Options) : SystemLink.Options := match r with | .ok s => s | .error _ => {output := ""}
computed o1 : SystemLink.Options := opt ((System.settings (System.yielding j1) .x86 none : Snapshot _).run files)
theorem setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by rw [go_is]; kernel_rfl
end SystemExport
