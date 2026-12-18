# Run in the x64 Native Tools environment for the toolset under test.
param([Parameter(Mandatory)][string]$Bald)
$ErrorActionPreference = 'Stop'
$bald = (Resolve-Path $Bald).Path
$bin = Join-Path $env:VCToolsInstallDir 'bin\Hostx64\x64'
$cl = Join-Path $bin 'cl.exe'
if ((Get-Command cl.exe).Source -ne $cl) {
    throw "Select the matching Hostx64 x64 compiler first ($cl)"
}
$pdbutil = (Get-Command llvm-pdbutil.exe -ErrorAction Stop).Source
$version = (Get-Item (Join-Path $bin 'c2.dll')).VersionInfo.FileVersionRaw
Write-Host "Validating installed MSVC x64 C2 $version in $bin"
$work = New-Item -ItemType Directory -Path "target/c2-$([guid]::NewGuid())"
$previous = $env:BALD_INTERNAL_C2_VERSION
try {
    # Restrict the disposable Rust companion to this exact x64 patch.
    # No environment variable can enable an untested patch at link time.
    $env:BALD_INTERNAL_C2_VERSION = "$version"
    cargo build --locked --profile ci-test -p bald-c2 --target-dir $work.FullName
    if ($LASTEXITCODE) { throw 'Failed to build the candidate helper' }
    $helper = Join-Path $work.FullName 'ci-test/bald-c2.exe'
    python -u scripts/probe-msvc-ltcg.py --bald $bald --direct-c2 --backend $helper --runtime --bigobj --pdbutil $pdbutil
    if ($LASTEXITCODE) { throw "C2 $version did not pass validation" }
    # Test normal discovery and the interactive default-library protocol
    # in isolation. Leave an existing installation alone on failure.
    $name = "bald-c2-bc26-x64-$version.exe"
    $candidate = Join-Path $work.FullName $name
    $staged = Join-Path $work.FullName 'bald-pe.exe'
    Move-Item -LiteralPath $helper -Destination $candidate
    Copy-Item -LiteralPath $bald -Destination $staged
    python -u scripts/probe-msvc-ltcg.py --bald $staged --direct-c2 --runtime --pdbutil $pdbutil
    if ($LASTEXITCODE) { throw "Automatic /LTCG did not pass validation with C2 $version" }
    $destination = Join-Path (Split-Path -Parent $bald) $name
    Move-Item -LiteralPath $candidate -Destination $destination -Force
    Write-Host "Validated $destination. This Bald executable now selects C2 $version automatically."
} finally {
    $env:BALD_INTERNAL_C2_VERSION = $previous
    Remove-Item -LiteralPath $work.FullName -Recurse -Force
}
