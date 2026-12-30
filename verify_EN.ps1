<#
.SYNOPSIS
    Independent Lean 4 verification and axiom audit script for canon_base9 EN.lean.
.DESCRIPTION
    Builds the project with Lake, scans Lean sources for sorry,
    validates the axiom audit file (default: audit_EN.txt) against
    sorryAx or forbidden axioms, and writes a reproducible report.
#>
param(
    [string]$ProjectRoot = ".",
    [string]$ExpectedAudit = "audit_EN.txt",
    [string]$OutputReport = "audit_EN_report.txt",
    [switch]$SkipBuild
)

$ErrorActionPreference = "Stop"
Set-Location -LiteralPath $ProjectRoot

Write-Host "=== CanonBase9 EN Verification ===" -ForegroundColor Cyan
Write-Host "Root: $(Get-Location)"

$toolchain = if (Test-Path "lean-toolchain") { (Get-Content "lean-toolchain" -Raw).Trim() } else { "unknown" }
$leanVer = try { (lean --version 2>&1 | Out-String).Trim() } catch { "lean not in PATH" }
Write-Host "Toolchain: $toolchain | Lean: $leanVer"

if (-not $SkipBuild) {
    Write-Host "[1/3] Building project with lake build..." -ForegroundColor Yellow
    lake build
    if ($LASTEXITCODE -ne 0) {
        throw "lake build failed with exit code $LASTEXITCODE"
    }
} else {
    Write-Host "[1/3] Skipping lake build (-SkipBuild)." -ForegroundColor DarkYellow
}

Write-Host "[2/3] Scanning Lean sources for sorry / axiom hazards..." -ForegroundColor Yellow
$leanFiles = Get-ChildItem -Path "CanonBase9" -Filter "*.lean" -Recurse -ErrorAction SilentlyContinue
if (Test-Path "CanonBase9.lean") {
    $leanFiles = @((Get-Item "CanonBase9.lean")) + $leanFiles
}

$sorryHits = @()
foreach ($f in $leanFiles) {
    $matches = Select-String -Path $f.FullName -Pattern '\bsorry\b' -ErrorAction SilentlyContinue
    if ($matches) {
        foreach ($m in $matches) {
            $sorryHits += "$($f.Name):$($m.LineNumber): $($m.Line.Trim())"
        }
    }
}

Write-Host "[3/3] Checking audit output..." -ForegroundColor Yellow
$auditLines = @()
if (Test-Path $ExpectedAudit) {
    $raw = Get-Content -Path $ExpectedAudit -Raw
    $auditLines = ($raw -split "`r?`n") | Where-Object { $_.Trim() -ne "" }
}

$forbiddenAxioms = $auditLines | Where-Object { $_ -match 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' }
$axiomFreeCount = ($auditLines | Where-Object { $_ -match 'does not depend on any axioms$' }).Count
$totalEntries = ($auditLines | Where-Object { $_ -match "^'.+'\s+(does not depend on any axioms|depends on axioms:)" }).Count

$timestamp = Get-Date -Format "yyyy-MM-dd HH:mm:ss zzz"
$report = @(
    "CanonBase9 EN Verification Report"
    "Timestamp: $timestamp"
    "Toolchain: $toolchain"
    "Lean Version: $leanVer"
    "Files scanned: $($leanFiles.Count)"
    "Sorry occurrences in .lean: $($sorryHits.Count)"
    "Expected audit file: $ExpectedAudit (exists=$(Test-Path $ExpectedAudit))"
    "Audit entries parsed: $totalEntries"
    "Axiom-free declarations: $axiomFreeCount"
    "Forbidden axiom hits: $($forbiddenAxioms.Count)"
    ""
)

if ($sorryHits.Count -gt 0) {
    $report += "--- SORRY HITS ---"
    $report += $sorryHits
    $report += ""
}
if ($forbiddenAxioms.Count -gt 0) {
    $report += "--- FORBIDDEN AXIOMS ---"
    $report += $forbiddenAxioms
    $report += ""
}

$report -join "`r`n" | Set-Content -Path $OutputReport -Encoding UTF8
Write-Host "Report written to: $OutputReport" -ForegroundColor Green

if ($sorryHits.Count -gt 0 -or $forbiddenAxioms.Count -gt 0) {
    Write-Error "Verification FAILED: found sorry or forbidden axioms."
    exit 1
}

Write-Host "Verification PASSED (0 sorry, 0 forbidden axioms)." -ForegroundColor Green
exit 0