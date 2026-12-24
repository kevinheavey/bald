# Step into each marked call of a program with Visual Studio's debugger, and
# write what it says as JSON. verify-native-relinks.py runs this.
param([string]$Image, [string]$Stops, [string]$Result)
$ErrorActionPreference = 'Stop'

# Visual Studio answers "busy" while it works: ask again, as COM clients must.
function Ask([scriptblock]$What) {
    for ($try = 0; ; $try++) {
        try { return & $What } catch {
            if ($try -ge 120) { throw }
            Start-Sleep -Milliseconds 500
        }
    }
}

$vswhere = Join-Path ${env:ProgramFiles(x86)} 'Microsoft Visual Studio\Installer\vswhere.exe'
$version = (& $vswhere -latest -products * -property installationVersion).Split('.')[0]
# The first start on a machine asks for settings, and aborts what COM asks for.
$devenv = & $vswhere -latest -products * -property productPath
Start-Process $devenv -ArgumentList '/ResetSettings', 'General', '/Command', 'File.Exit' -Wait
$dte = New-Object -ComObject "VisualStudio.DTE.$version.0"
try {
    Ask { $dte.SuppressUI = $true }
    Ask { $dte.MainWindow.Visible = $true }
    # Opening a program makes a solution whose only project it is.
    Ask { $dte.Solution.Open($Image) }
    foreach ($stop in ($Stops | ConvertFrom-Json)) {
        Ask { $dte.Debugger.Breakpoints.Add('', $stop[0], $stop[1]) } | Out-Null
    }
    $seen = @()
    function Look([string]$At) {
        for ($i = 0; $i -lt 240 -and (Ask { $dte.Debugger.CurrentMode }) -ne 2; $i++) { Start-Sleep -Milliseconds 250 }
        $frames = @(); $locals = @()
        if ((Ask { $dte.Debugger.CurrentMode }) -eq 2) {
            foreach ($frame in (Ask { $dte.Debugger.CurrentThread.StackFrames })) {
                if ([IO.Path]::GetFileName($frame.Module) -in 'out.exe', 'shapes.dll') { $frames += $frame.FunctionName }
            }
            foreach ($local in (Ask { $dte.Debugger.CurrentStackFrame.Locals })) { $locals += "$($local.Name) = $($local.Value)" }
        }
        $script:seen += @{ at = $At; frames = @($frames | Where-Object { $_ -notmatch 'crt|CRT' }); locals = $locals }
    }
    Ask { $dte.Debugger.Go($false) }
    foreach ($stop in ($Stops | ConvertFrom-Json)) {
        Look 'stop'
        Ask { $dte.Debugger.StepInto($false) }
        Look "step $($stop[2])"
        # Past the opening brace and the first variable.
        Ask { $dte.Debugger.StepOver($true) }
        Ask { $dte.Debugger.StepOver($true) }
        Look 'next'
        Ask { $dte.Debugger.StepOut($false) }
        Look 'out'
        Ask { $dte.Debugger.Go($false) }
    }
    ConvertTo-Json -Depth 5 -InputObject $seen | Set-Content -Encoding utf8 $Result
} finally {
    try { $dte.Debugger.Stop($false) } catch { Write-Host $_ }
    try { $dte.Quit() } catch { Write-Host $_ }
}
