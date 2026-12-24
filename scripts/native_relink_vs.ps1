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
# Visual Studio aborts a request to open a program itself, so name it in a
# solution as the project that debugs it.
$none = '00000000-0000-0000-0000-000000000000'
$solution = [IO.Path]::ChangeExtension($Image, '.sln')
@"

Microsoft Visual Studio Solution File, Format Version 12.00
# Visual Studio Version $version
Project("{911E67C6-3D85-4FCE-B560-20A9C3E3FF48}") = "out", "$Image", "{6E3A2C52-8E0B-4F55-9D8C-0B5E5B0E7C11}"
	ProjectSection(DebuggerProjectSystem) = preProject
		PortSupplier = $none
		Executable = $Image
		StartingDirectory = $([IO.Path]::GetDirectoryName($Image))
		Environment = Default
		LaunchingEngine = $none
		UseLegacyDebugEngines = No
		LaunchSQLEngine = No
		AttachLaunchAction = No
	EndProjectSection
EndProject
Global
	GlobalSection(SolutionConfigurationPlatforms) = preSolution
		Release|x64 = Release|x64
	EndGlobalSection
	GlobalSection(ProjectConfigurationPlatforms) = postSolution
		{6E3A2C52-8E0B-4F55-9D8C-0B5E5B0E7C11}.Release|x64.ActiveCfg = Release
	EndGlobalSection
EndGlobal
"@ | Set-Content -Encoding utf8 $solution

# The first start on a machine asks for settings, and aborts what COM asks for.
$devenv = & $vswhere -latest -products * -property productPath
Start-Process $devenv -ArgumentList '/ResetSettings', 'General', '/Command', 'File.Exit' -Wait
$dte = New-Object -ComObject "VisualStudio.DTE.$version.0"
try {
    Ask { $dte.SuppressUI = $true }
    Ask { $dte.MainWindow.Visible = $true }
    Ask { $dte.Solution.Open($solution) }
    foreach ($stop in ($Stops | ConvertFrom-Json)) {
        Ask { $dte.Debugger.Breakpoints.Add('', $stop[0], $stop[1]) } | Out-Null
    }
    $seen = @()
    function Read-Stop([string]$At) {
        $frames = @(); $locals = @()
        foreach ($frame in (Ask { $dte.Debugger.CurrentThread.StackFrames })) {
            if ([IO.Path]::GetFileName($frame.Module) -in 'out.exe', 'shapes.dll') { $frames += $frame.FunctionName }
        }
        if ($At -eq 'next') {
            foreach ($local in (Ask { $dte.Debugger.CurrentStackFrame.Locals })) { $locals += "$($local.Name) = $($local.Value)" }
        }
        @{ at = $At; frames = @($frames | Where-Object { $_ -notmatch 'crt|CRT|invoke_main' }); locals = $locals }
    }
    # Visual Studio fills in the stack and the variables after it says that the
    # program stopped: look until it has said the same three times.
    function Look([string]$At) {
        for ($i = 0; $i -lt 240 -and (Ask { $dte.Debugger.CurrentMode }) -ne 2; $i++) { Start-Sleep -Milliseconds 250 }
        $stop = @{ at = $At; frames = @(); locals = @() }
        if ((Ask { $dte.Debugger.CurrentMode }) -eq 2) {
            $last = ''; $same = 0
            for ($i = 0; $i -lt 40 -and $same -lt 2; $i++) {
                Start-Sleep -Milliseconds 300
                $stop = Read-Stop $At
                $now = ConvertTo-Json -Compress -InputObject @($stop.frames, $stop.locals)
                $full = $stop.frames.Count -gt 0 -and ($At -ne 'next' -or $stop.locals.Count -gt 0)
                $same = if ($full -and $now -eq $last) { $same + 1 } else { 0 }
                $last = $now
            }
        }
        $script:seen += $stop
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
