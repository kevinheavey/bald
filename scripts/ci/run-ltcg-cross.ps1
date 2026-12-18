# Execute each saved image on a Windows host that can run the target ABI.
param([Parameter(Mandatory)][string]$Directory)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
$Directory = (Resolve-Path -LiteralPath $Directory).Path
foreach ($name in 'MD', 'MT', 'lazy', 'per-file', 'cold', 'warm', 'edit', 'repeat') {
  $expected = if ($name -in 'edit', 'repeat') { 46 } else { 42 }
  $program = Join-Path $Directory "$name.exe"
  $output = & $program
  $code = $LASTEXITCODE
  if ($code -ne $expected -or "$output" -cne "sum $expected") {
    throw "$name returned $code and '$output', expected $expected and 'sum $expected'"
  }
  Write-Host "$name returned $code and '$output'"
}
exit 0
