# The runner replaces its command files at each step. Save the installer's
# environment changes privately until the workflow joins this process.
$ErrorActionPreference = 'Stop'
$env:GITHUB_ENV = "$env:RUNNER_TEMP\toolchain.env"
$env:GITHUB_PATH = "$env:RUNNER_TEMP\toolchain.path"

# Rustup, the SDK builder and the PDB test driver only need MSVC.
$llvm = Start-Process pwsh -NoNewWindow -PassThru -ArgumentList '-NoProfile', '-File', 'scripts/ci-install-windows-llvm.ps1'
try {
  cargo build --locked -p bald-lto-build
  if ($LASTEXITCODE) { throw "SDK builder compilation failed ($LASTEXITCODE)" }
  if ($env:JOB -eq 'windows-release') {
    cargo test --locked -p bald-test-support-drivers --test pdb_debugger --no-run
    if ($LASTEXITCODE) { throw "PDB test compilation failed ($LASTEXITCODE)" }
  }
} finally {
  $llvm.WaitForExit()
}
if ($llvm.ExitCode -ne 0) { throw "LLVM installation failed ($($llvm.ExitCode))" }

# The process may have exited before the next step can read its exit code.
New-Item -ItemType File -Path "$env:RUNNER_TEMP\toolchain.ready" | Out-Null
