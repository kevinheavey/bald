# Exercise each native compiler with its own headers and libraries.
param([Parameter(Mandatory)][string]$Bald)
$ErrorActionPreference = 'Stop'
$pinned = $env:VCToolsInstallDir.TrimEnd('\')
$latest = Get-ChildItem "$env:VSINSTALLDIR\VC\Tools\MSVC" -Directory |
    Where-Object {
        $_.Name -match '^14\.\d+\.\d+$' -and
        (Test-Path "$($_.FullName)\bin\Hostarm64\arm64\c2.dll") -and
        (Test-Path "$($_.FullName)\include\vector") -and
        (Test-Path "$($_.FullName)\lib\arm64\libcmt.lib")
    } | Sort-Object { [version]$_.Name } -Descending | Select-Object -First 1
if (-not $latest) { throw 'No complete Hostarm64 compiler' }
$path = $env:PATH
$include = ($env:INCLUDE -split ';' | Where-Object { $_ -notlike "$pinned\*" }) -join ';'
$lib = ($env:LIB -split ';' | Where-Object { $_ -notlike "$pinned\*" }) -join ';'
$roots = @($pinned, $latest.FullName) | Select-Object -Unique
foreach ($tools in $roots) {
    $bin = Join-Path $tools 'bin\Hostarm64\arm64'
    $version = (Get-Item (Join-Path $bin 'c2.dll')).VersionInfo.FileVersionRaw
    Write-Host "Testing native ARM64 C2 $version"
    $env:VCToolsInstallDir = $tools
    $env:VCToolsVersion = Split-Path $tools -Leaf
    $env:PATH = "$bin;$path"
    $env:INCLUDE = "$tools\include;$include"
    $env:LIB = "$tools\lib\arm64;$lib"
    $images = Join-Path $env:RUNNER_TEMP "ltcg-arm64-$version"
    python -u scripts/probe-msvc-ltcg.py --bald $Bald --direct-c2 --pdbutil llvm-pdbutil.exe --cross-runtime $images
    if ($LASTEXITCODE) { throw "Native ARM64 linking failed with $version" }
    & "$PSScriptRoot\run-ltcg-cross.ps1" $images
    if ($LASTEXITCODE) { throw "Native ARM64 runtime test failed with $version" }
}
