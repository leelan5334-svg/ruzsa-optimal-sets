param([switch]$Record, [switch]$LeanOnly)
$ErrorActionPreference = 'Stop'
$python = Join-Path $HOME '.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe'
if (-not (Test-Path -LiteralPath $python)) {
    $python = (Get-Command python -CommandType Application -ErrorAction Stop).Source
}
$arguments = @('-B', '-X', 'utf8', (Join-Path $PSScriptRoot 'tools/verify.py'))
if ($Record) { $arguments += '--record' }
if ($LeanOnly) { $arguments += '--lean-only' }
& $python @arguments
if ($LASTEXITCODE -ne 0) { throw "Verification failed with exit code $LASTEXITCODE." }
