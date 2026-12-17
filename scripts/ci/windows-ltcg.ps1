# Run from the repository root after loading the x64 MSVC environment.
param([Parameter(Mandatory)][string]$Bald)
$ErrorActionPreference = 'Stop'
. .\scripts\windows-env.ps1 -Quiet
$pdbutil = (Get-Command llvm-pdbutil.exe -ErrorAction Stop).Source
$link = Join-Path $env:VCToolsInstallDir 'bin\Hostx64\x64\link.exe'
python -u scripts/probe-msvc-ltcg.py --bald $Bald --backend "$link" --runtime --pdbutil $pdbutil
if ($LASTEXITCODE) { exit $LASTEXITCODE }
$c2 = Join-Path $env:VCToolsInstallDir 'bin\Hostx64\x64\c2.dll'
$version = (Get-Item $c2).VersionInfo.FileVersionRaw
if ($version -ne [version]'19.44.35230.0') {
  # The private C2 interface needs an exact patch. Keep the runner's
  # pinned 14.44 headers, CRT and SDK, and stage the matching tools.
  $bin = Join-Path $env:RUNNER_TEMP "ltcg-$([guid]::NewGuid())\x64"
  python scripts/ci/msvc-ltcg-tools.py $bin
  if ($LASTEXITCODE) { exit $LASTEXITCODE }
  $env:PATH = "$bin;$env:PATH"
}
cl.exe /nologo /std:c++17 /W4 /O2 /EHsc /MT /D_CRT_SECURE_NO_WARNINGS /c scripts/bald-c2/main.cpp /Fotarget/bald-c2.obj
if ($LASTEXITCODE) { exit $LASTEXITCODE }
& $Bald --flavor lld-link /subsystem:console /entry:wmainCRTStartup /out:target/bald-c2.exe target/bald-c2.obj version.lib
if ($LASTEXITCODE) { exit $LASTEXITCODE }
python -u scripts/probe-msvc-ltcg.py --bald $Bald --direct-c2 --backend target/bald-c2.exe --bigobj --runtime --pdbutil $pdbutil
if ($LASTEXITCODE) { exit $LASTEXITCODE }
