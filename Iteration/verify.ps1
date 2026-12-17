param(
  [string]$MathlibPath = ''
)

$ErrorActionPreference = 'Stop'
if ($MathlibPath -eq '') {
  . (Join-Path $PSScriptRoot 'math.ps1')
} else {
  $m = (Resolve-Path -LiteralPath $MathlibPath).Path
  $mainBuild = Join-Path $m '.lake/build/lib/lean'
  $deps = Join-Path $m '.lake/packages'
  if (!(Test-Path -LiteralPath $mainBuild -PathType Container) -or
      !(Test-Path -LiteralPath $deps -PathType Container)) {
    throw 'Build the pinned Mathlib checkout and its dependencies before running this script.'
  }
  $paths = @((Join-Path $PSScriptRoot 'lean/.lake/build/lib/lean'), $mainBuild)
  $paths += Get-ChildItem -LiteralPath $deps -Directory |
    ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
  $env:LEAN_PATH = $paths -join [System.IO.Path]::PathSeparator
}
$logDir = Join-Path $PSScriptRoot 'logs'
if (!(Test-Path -LiteralPath $logDir -PathType Container)) {
  New-Item -Path $logDir -ItemType Directory | Out-Null
}
$log = Join-Path $logDir 'verify.log'
Push-Location (Join-Path $PSScriptRoot 'lean')
try {
  [Console]::OutputEncoding = [System.Text.UTF8Encoding]::new($false)
  $OutputEncoding = [Console]::OutputEncoding
  "Verification started $(Get-Date -Format o)" | Out-File -FilePath $log -Encoding utf8
  function Invoke-LeanCheck([string]$Program, [string[]]$Parameters) {
    & $Program @Parameters 2>&1 | ForEach-Object { "$_" | Out-File -FilePath $log -Encoding utf8 -Append; Write-Output "$_" }
    if ($LASTEXITCODE -ne 0) { throw "Failed $Program $Parameters" }
  }
  Invoke-LeanCheck lean @("--version")
  Invoke-LeanCheck lake @("build")
  Invoke-LeanCheck lean @("-o",".lake/build/lib/lean/Arithmetic.olean","Arithmetic.lean")
  Invoke-LeanCheck lean @("-o",".lake/build/lib/lean/Necessary.olean","Necessary.lean")
  Invoke-LeanCheck lean @("-o",".lake/build/lib/lean/Selection.olean","Selection.lean")
  Invoke-LeanCheck lean @("-o",".lake/build/lib/lean/Geometry.olean","Geometry.lean")
  foreach ($module in @("Batch", "Neighborhood", "RoundPlan", "Iteration/Placement", "Iteration/Depth", "Iteration/SeedProperties", "Reservations", "StampTimeline", "TicketWrite", "FrontierPrep", "BirthBlock", "RoundOrder", "SeedStart", "BirthBridge", "RoundLogic", "PointReadiness", "HeadPreparation", "StateLedger", "RoundState", "SlotReadiness", "NewDeferrals", "AgeDepth", "AnchorDepth", "TicketReadiness", "TerminalHistory", "CohortPurity", "BoardStock", "StockWorkspace", "StockFinish", "StockCarry", "LivePayment", "AddressFacts", "ProductDepth", "RootDepth", "WaitSweep", "Bookkeeping", "WorkPhase", "ChainDepth", "ReadyPayment", "CloseRound", "RootPayment", "OpenStage", "ExecuteRound", "PrepareRound", "StockNeighborhood", "Complete")) {
    Invoke-LeanCheck lean @("-DwarningAsError=true", "-o", ".lake/build/lib/lean/${module}.olean", "${module}.lean")
  }
  Invoke-LeanCheck lean @("-DwarningAsError=true", "Audit.lean")
  if (Select-String -Path $log -Pattern "sorryAx|declaration uses .sorry.") { throw "Placeholder detected" }
  $allow = @('propext', 'Classical.choice', 'Quot.sound')
  foreach ($theorem in @('Iteration.construction_goal_complete', 'Iteration.original_problem')) {
    $lines = @(Get-Content -LiteralPath $log | Where-Object { $_.StartsWith("'$theorem' ") })
    if ($lines.Count -ne 1) { throw "Missing or ambiguous axiom audit for $theorem" }
    if ($lines[0] -match 'depends on axioms: \[(.*)\]$') {
      foreach ($axiom in ($Matches[1] -split ',\s*')) {
        if ($axiom -notin $allow) { throw "Unexpected axiom for $theorem : $axiom" }
      }
    } elseif ($lines[0] -notmatch 'does not depend on any axioms$') {
      throw "Unrecognized axiom audit for $theorem"
    }
  }
  "PASS - complete Lean proof of the original equation; no placeholders." | ForEach-Object { "$_" | Out-File -FilePath $log -Encoding utf8 -Append; Write-Output "$_" }
} finally { Pop-Location }









