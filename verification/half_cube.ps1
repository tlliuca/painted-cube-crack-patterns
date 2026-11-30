$ErrorActionPreference = 'Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'HalfCubeCheck.cs') -CompilerOptions '/optimize+'
[HalfCubeCheck]::Run()