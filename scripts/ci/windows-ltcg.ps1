# Run from the repository root after loading the x64 MSVC environment.
param([Parameter(Mandatory)][string]$Bald, [switch]$Versions)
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
$direct = @('--bald', $Bald, '--direct-c2', '--bigobj', '--pdbutil', $pdbutil)
if ($Versions) { $direct += @('--rounds', '8') }
python -u scripts/probe-msvc-ltcg.py @direct --runtime
if ($LASTEXITCODE) { exit $LASTEXITCODE }

if ($Versions) {
  python -u scripts/probe-msvc-ltcg.py --bald $Bald --direct-c2 --benchmark-projects --rounds 8 --pdbutil $pdbutil
  if ($LASTEXITCODE) { exit $LASTEXITCODE }
  # Cover both weak search rules and each x64 IPDB layout. Keep the extra
  # runs CRT-free so no alternate compiler consumes the runner's C++ headers.
  $originalPath = $env:PATH
  $compiler = (Get-Command cl.exe).Source
  foreach ($toolset in '14.35', '14.50', '14.51', '14.52') {
    $bin = Join-Path $env:RUNNER_TEMP "ltcg-$toolset\x64"
    python scripts/ci/msvc-ltcg-tools.py $bin --toolset $toolset
    if ($LASTEXITCODE) { exit $LASTEXITCODE }
    $env:PATH = "$bin;$originalPath"
    $extra = @()
    if ($toolset -eq '14.50') { $extra = @('--incompatible-cl', $compiler) }
    python -u scripts/probe-msvc-ltcg.py @direct @extra
    if ($LASTEXITCODE) { exit $LASTEXITCODE }
  }
  $env:PATH = $originalPath
}
