. "$PSScriptRoot\..\Environment\env.ps1"
$m = "$PSScriptRoot\..\Environment\projects\Mathlib"
$paths = @("$PSScriptRoot\lean\.lake\build\lib\lean", "$m\.lake\build\lib\lean")
$paths += Get-ChildItem "$m\.lake\packages" -Directory | ForEach-Object { "$($_.FullName)\.lake\build\lib\lean" }
$env:LEAN_PATH = $paths -join ';'

