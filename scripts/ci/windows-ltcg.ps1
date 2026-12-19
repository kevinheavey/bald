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
  # Stage all four toolsets in parallel so downloads do not serialize.
  $toolsets = @('14.35', '14.50', '14.51', '14.52')
  $wd = $PWD.Path
  $stageJobs = @()
  foreach ($toolset in $toolsets) {
    $bin = Join-Path $env:RUNNER_TEMP "ltcg-$toolset\x64"
    $stageJobs += Start-Job -ArgumentList $wd, $bin, $toolset -ScriptBlock {
      param($dir, $dest, $ts)
      $ErrorActionPreference = 'Stop'
      Set-Location $dir
      python scripts/ci/msvc-ltcg-tools.py $dest --toolset $ts
      if ($LASTEXITCODE) { throw "Failed to stage toolset $ts ($LASTEXITCODE)" }
    }
  }
  foreach ($job in $stageJobs) {
    Wait-Job $job | Out-Null
    Receive-Job $job -ErrorAction Stop
    $state = $job.State
    Remove-Job $job
    if ($state -ne 'Completed') { throw "Toolset staging job ended in state $state" }
  }
  $originalPath = $env:PATH
  $compiler = (Get-Command cl.exe).Source
  foreach ($toolset in $toolsets) {
    $bin = Join-Path $env:RUNNER_TEMP "ltcg-$toolset\x64"
    $env:PATH = "$bin;$originalPath"
    $extra = @()
    if ($toolset -eq '14.50') { $extra = @('--incompatible-cl', $compiler) }
    python -u scripts/probe-msvc-ltcg.py @direct @extra
    if ($LASTEXITCODE) { exit $LASTEXITCODE }
  }
  $env:PATH = $originalPath
}
