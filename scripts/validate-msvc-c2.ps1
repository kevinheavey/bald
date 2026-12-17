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
try {
    $obj = Join-Path $work.FullName 'candidate.obj'
    $helper = Join-Path $work.FullName 'candidate.exe'
    & $cl /nologo /std:c++17 /W4 /O2 /EHsc /MT /D_CRT_SECURE_NO_WARNINGS /DBALD_C2_VALIDATE_INSTALLED /c scripts/bald-c2/main.cpp "/Fo$obj"
    if ($LASTEXITCODE) { throw 'Failed to compile the candidate helper' }
    & $bald --flavor lld-link /incremental:no /subsystem:console /entry:wmainCRTStartup "/out:$helper" $obj version.lib
    if ($LASTEXITCODE) { throw 'Failed to link the candidate helper' }
    python -u scripts/probe-msvc-ltcg.py --bald $bald --direct-c2 --backend $helper --runtime --bigobj --pdbutil $pdbutil
    if ($LASTEXITCODE) { throw "C2 $version did not pass validation" }
    $destination = "target/bald-c2-x64-$version.exe"
    Move-Item -LiteralPath $helper -Destination $destination -Force
    Write-Host "Validated helper at $destination"
} finally {
    Remove-Item -LiteralPath $work.FullName -Recurse -Force
}
