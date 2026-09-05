[CmdletBinding()]
param(
    [ValidateSet('reference','rad','bald')][string[]]$Arms = @('reference','rad','bald')
)
$ErrorActionPreference = 'Stop'
$name = 'Bald-Chromium-Runtime-Probe'
if (Get-ScheduledTask -TaskName $name -ErrorAction SilentlyContinue) { throw 'Probe task already exists; inspect it before retrying' }
$script = 'C:\Users\Administrator\validate-chrome-runtime.ps1'
$wrapper = 'C:\Users\Administrator\validate-chrome-runtime-system.ps1'
@'
$ErrorActionPreference = 'Stop'
try {
  & C:\Users\Administrator\validate-chrome-runtime.ps1 -Arms @(@ARMS@) *> C:\Users\Administrator\bald-results\chromium-link\runtime-system.log
  'passed' | Set-Content C:\Users\Administrator\bald-results\chromium-link\runtime-system-status.txt
  exit 0
} catch {
  $_ | Out-String | Add-Content C:\Users\Administrator\bald-results\chromium-link\runtime-system.log
  'failed' | Set-Content C:\Users\Administrator\bald-results\chromium-link\runtime-system-status.txt
  exit 1
}
'@.Replace('@ARMS@', (($Arms | ForEach-Object { "'$_'" }) -join ',')) | Set-Content $wrapper -Encoding ASCII
$action = New-ScheduledTaskAction -Execute 'powershell.exe' -Argument "-NoProfile -NonInteractive -ExecutionPolicy Bypass -File $wrapper"
$principal = New-ScheduledTaskPrincipal -UserId 'SYSTEM' -LogonType ServiceAccount -RunLevel Highest
Register-ScheduledTask -TaskName $name -Action $action -Principal $principal | Out-Null
Start-ScheduledTask -TaskName $name
for ($i=0; $i -lt 45; $i++) {
  Start-Sleep -Seconds 1
  if ((Get-ScheduledTask -TaskName $name).State -ne 'Running') { break }
}
$state = (Get-ScheduledTask -TaskName $name).State
if ($state -eq 'Running') { 'Probe still running; inspect the task and logs before retrying'; exit 0 }
Get-ScheduledTaskInfo -TaskName $name | Select-Object LastTaskResult,LastRunTime
Unregister-ScheduledTask -TaskName $name -Confirm:$false
Get-Content C:\Users\Administrator\bald-results\chromium-link\runtime-system.log -Tail 30
