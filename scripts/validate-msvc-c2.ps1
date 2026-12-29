# Use a Native Tools prompt for the host and target under test.
param([Parameter(Mandatory)][string]$Bald, [switch]$Arm64EC)
$ErrorActionPreference = 'Stop'
$bald = (Resolve-Path -LiteralPath $Bald).Path
$cl = (Get-Command cl.exe -ErrorAction Stop).Source
$bin = Split-Path $cl -Parent
$target = (Split-Path $bin -Leaf).ToLowerInvariant()
$tools = Split-Path $bin -Parent
$compilerHost = (Split-Path $tools -Leaf).ToLowerInvariant()
if ($target -notin 'x86', 'x64', 'arm64' -or $compilerHost -notin 'hostx64', 'hostarm64' -or
    $bin -ne (Join-Path $env:VCToolsInstallDir "bin\$compilerHost\$target")) {
    throw "Select Hostx64 or Hostarm64 x64, x86 or ARM64 tools from VCToolsInstallDir"
}
$nativeArm = $compilerHost -eq 'hostarm64'
$crossIntel = $nativeArm -and $target -ne 'arm64'
$platform = if ($crossIntel) { "arm64-$target" } elseif ($nativeArm) { 'arm64-native' } else { $target }
if ($Arm64EC) {
    if ($target -ne 'arm64') { throw "Select the ARM64 target tools for -Arm64EC" }
    $platform = if ($nativeArm) { 'arm64ec-native' } else { 'arm64ec' }
}
$rustTarget = if ($nativeArm) { 'aarch64-pc-windows-msvc' } else { 'x86_64-pc-windows-msvc' }
$machine = if ($nativeArm) { 0xaa64 } else { 0x8664 }
$reader = [System.IO.BinaryReader]::new([System.IO.File]::OpenRead($bald))
try {
    $reader.BaseStream.Position = 0x3c
    $reader.BaseStream.Position = $reader.ReadUInt32()
    if ($reader.ReadUInt32() -ne 0x4550 -or $reader.ReadUInt16() -ne $machine) {
        throw "Use a Bald executable built for $rustTarget with these tools"
    }
} finally {
    $reader.Dispose()
}
if (-not $Arm64EC -and -not $crossIntel) { $pdbutil = (Get-Command llvm-pdbutil.exe -ErrorAction Stop).Source }
$version = (Get-Item (Join-Path $bin 'c2.dll')).VersionInfo.FileVersionRaw
Write-Host "Validating installed MSVC $platform C2 $version in $bin"
$work = New-Item -ItemType Directory -Path "target/c2-$([guid]::NewGuid())"
$previous = $env:BALD_INTERNAL_C2_VERSION
try {
    # The pin is compiled in. A link-time environment variable cannot
    # enable a new patch or reuse validation for another platform.
    $env:BALD_INTERNAL_C2_VERSION = if ($platform -eq 'x64') { "$version" } else { "$platform-$version" }
    $path = $env:PATH
    $lib = $env:LIB
    try {
        # The worker runs on the host even when the selected SDK and CRT
        # libraries in the developer environment are for the target.
        if ($crossIntel) {
            $env:PATH = "$tools\arm64;$path"
            $env:LIB = ($lib -split ';' | ForEach-Object { $_ -replace "\\$target\\?$", '\arm64' }) -join ';'
        } elseif (-not $nativeArm -and $target -ne 'x64') {
            $env:PATH = "$tools\x64;$path"
            $env:LIB = ($lib -split ';' | ForEach-Object { $_ -replace "\\$target\\?$", '\x64' }) -join ';'
        }
        cargo build --locked --profile ci-test -p bald-c2 --target $rustTarget --target-dir $work.FullName
        if ($LASTEXITCODE) { throw 'Failed to build the candidate helper' }
    } finally {
        $env:PATH = $path
        $env:LIB = $lib
    }
    $helper = Join-Path $work.FullName "$rustTarget\ci-test\bald-c2.exe"
    if (-not $Arm64EC -and -not $crossIntel) {
        $options = @('--direct-c2', '--pdbutil', $pdbutil)
        if ($target -eq 'x64') { $options += '--runtime' }
        $checks = @()
        if ($target -eq 'x64') { $checks += '--bigobj' }
        python -u scripts/probe-msvc-ltcg.py --bald $bald --backend $helper @options @checks
        if ($LASTEXITCODE) { throw "C2 $version did not pass validation" }
    }
    # Test automatic discovery in isolation before installing anything.
    $name = "bald-c2-bc26-$platform-$version.exe"
    $candidate = Join-Path $work.FullName $name
    $staged = Join-Path $work.FullName 'bald-pe.exe'
    Move-Item -LiteralPath $helper -Destination $candidate
    Copy-Item -LiteralPath $bald -Destination $staged
    if ($crossIntel) {
        python -u scripts/ci/msvc-host-cross.py $staged --validate $candidate
    } elseif ($Arm64EC) {
        python -u scripts/ci/msvc-arm64ec.py $staged --validate $candidate
    } else {
        python -u scripts/probe-msvc-ltcg.py --bald $staged @options
    }
    if ($LASTEXITCODE) { throw "Automatic /LTCG did not pass validation with C2 $version" }
    if (-not $Arm64EC -and -not $crossIntel -and $target -ne 'x64') {
        $images = Join-Path $work.FullName 'images'
        python -u scripts/probe-msvc-ltcg.py --bald $staged @options --cross-runtime $images
        if ($LASTEXITCODE) { throw "C++ runtime links failed with C2 $version" }
        if ($nativeArm -or $target -eq 'x86') {
            & "$PSScriptRoot\ci\run-ltcg-cross.ps1" $images
            if ($LASTEXITCODE) { throw "C++ runtime checks failed with C2 $version" }
        }
    }
    $destination = Join-Path (Split-Path -Parent $bald) $name
    Move-Item -LiteralPath $candidate -Destination $destination -Force
    Write-Host "Validated $destination. This Bald executable now selects C2 $version automatically."
} finally {
    $env:BALD_INTERNAL_C2_VERSION = $previous
    Remove-Item -LiteralPath $work.FullName -Recurse -Force
}
